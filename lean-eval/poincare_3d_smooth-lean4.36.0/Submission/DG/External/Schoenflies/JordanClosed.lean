-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/Schoenflies/Jordan.lean, DifferentialGeometry/External/Schoenflies/ArcCollars.lean, DifferentialGeometry/External/Schoenflies/PolyArcRealize.lean, DifferentialGeometry/External/Schoenflies/JordanClosed.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.Schoenflies.AccessibleJoin
import Submission.DG.External.Schoenflies.CrosscutCells
import Submission.DG.External.Schoenflies.JordanSeparates
import Submission.DG.External.Schoenflies.TwoArcs
import Submission.DG.External.Schoenflies.Concatenate
import Submission.DG.External.Schoenflies.GeneralCrosscut
import Submission.DG.External.Schoenflies.PolygonalJordan
import Submission.DG.External.Schoenflies.Realization
import Submission.DG.External.Schoenflies.SquareCycle

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/Schoenflies/Jordan.lean ======
section


/-!
# The Jordan curve theorem

The complement of a Jordan curve has exactly two regions, one bounded and one unbounded, and
both have the curve as their boundary. That is `Schoenflies.IsSeparating C` — the very
predicate `Schoenflies/CrosscutCells.lean` introduces and
`Schoenflies.ClosedPolygon.polygonal_jordan` establishes for a polygon — so every consumer of
the polygonal case applies verbatim to the general one, `inside C` and `outside C` included.

Everything here takes one hypothesis, carried explicitly through every statement
that needs it:

    harc : ∀ A : Set Plane, IsArc A → IsConnected Aᶜ

which is `thm:arc-complement`, the complement of a simple arc is connected. Nothing else is
assumed; in particular no part of `thm:jordan` itself is.

## The two theorems

`lem:accessible-dense` (`Schoenflies.accessible_dense`) says the points of `C` reachable from a
fixed `x ∉ C` by a polygonal arc meeting `C` only at its endpoint are dense in `C`. Its proof
is the blueprint's: delete a small open subarc `J₀`, leaving a simple arc whose complement is
connected by `harc`; join `x` there to a point of another component of `Cᶜ`; the joining chain
must cross `C`, and it can only do so inside `J₀`.

`thm:jordan` (`Schoenflies.IsJordanCurve.isSeparating`) then needs "at most two components",
which is `Schoenflies.not_three_components`, and the boundary clause, which is
`lem:accessible-dense` again: an accessible point is a limit of the region it is accessible
from, so `C` lies in the closure of each region and, being disjoint from both, in each
frontier.

## Three places where this departs from the blueprint's route

**The first meeting is taken on a vertex list, not on a parametrisation.**
`Schoenflies.exists_first_meeting` recurses on the list: on the first segment the first hit is
the infimum of the hitting parameters, and if the first segment misses the obstacle it is
swallowed by the component of the start and the recursion moves on. It returns the *initial
chain*, so both consumers — the accessibility of the meeting point, and the third branch of a
tripod — read off the same lemma.

**The tripod is built without a graph.** The blueprint overlays the three access arcs
(`lem:polygonal-overlay`), takes a minimal connected spanning subgraph, and extracts its unique
degree-three vertex by `lem:three-leaf-tree`. `Schoenflies.exists_tripod` instead joins the
first two terminals by a crosscut (`lem:accessible-endpoints`), runs a chain from the third
terminal to that crosscut, and takes the first meeting: that meeting point *is* the branch
vertex, and cutting the crosscut there (`IsArcBetween.exists_split`) gives the other two
branches. Neither `Schoenflies.polygonal_overlay` nor `Graph.IsTree.three_leaves` is used.

**The nine terminals are chosen in nine prescribed parameter windows.** The blueprint chooses
them distinct — proving that a dense set meets a nonempty relatively open subarc infinitely
often — and then *orders* the three on each closed arc `Q_j` to find the middle one `y_j`.
`Schoenflies.exists_windows` supplies nine pairwise separated windows inside `(0,1)`, in three
blocks of three; distinctness is then disjointness of the windows, the middle terminal of a
block is always the one with row index `1`, and no order on the curve is ever constructed. The
blueprint's `Q_j` never appears: only the parameter blocks `[t 0 j, t 2 j]` do.

## Blueprint

* `Schoenflies.exists_first_meeting_segment`, `Schoenflies.exists_first_meeting`,
  `Schoenflies.exists_arc_to_first_meeting`, `Schoenflies.polyAccessible_first_meeting` — the
  first-meeting machinery `lem:accessible-dense` and `thm:jordan` both run on. General enough
  to be hoisted if a second module needs it.
* `Schoenflies.PolyAccessible.mem_closure` — an accessible point of `∂Ω` lies in `closure Ω`.
* `Schoenflies.IsLoop.compl_openArc` — `lem:jordan-circle` in the form used here: the curve
  minus an open subarc is the complementary closed arc.
* `Schoenflies.exists_polyAccessible_openArc`, `Schoenflies.accessible_dense` —
  `lem:accessible-dense`, in the parameter form the proof produces and in the closure form.
* `Schoenflies.exists_tripod` — the three internally disjoint branches of the blueprint's
  `T_i`, at the H5 step of `thm:jordan`.
* `Schoenflies.exists_windows`, `Schoenflies.uIcc_inter_uIcc_mid` — the choice of the nine
  terminals and the middle-point bookkeeping that replaces "order `p_{1j}, p_{2j}, p_{3j}`
  along `Q_j`".
* `Schoenflies.not_three_components` — the `K(3,3)` half of `thm:jordan`, through
  `Graph.IsArcK33.elim` (`cor:k33-subdivision`).
* `Schoenflies.subset_closure_of_accessible_dense`, `Schoenflies.IsJordanCurve.isSeparating` —
  `thm:jordan`.
-/

open Bornology Metric Set unitInterval

namespace Schoenflies

variable {C S U Ω : Set Plane} {u v : Plane}

/-! ### The first meeting of a polygonal chain with a closed set

A chain that starts off a closed obstacle `S` and eventually hits it has a *first* hit, and
the piece of the chain before it never leaves the component of `U` its start lies in. This is
the only reason `lem:accessible-dense` produces an *accessible* point rather than merely a
point of the curve, and it is proved by structural recursion on the vertex list: on the first
segment the first hit is the infimum of the hitting parameters, and if the first segment
misses `S` the segment itself is swallowed by the component and the recursion moves on. -/

/-- **The first meeting on a single segment.** The parameter interval of the hits is closed and
bounded below, so it has a least element; before it the segment stays in `U`, hence in the
component of `U` carrying the near endpoint. -/
theorem exists_first_meeting_segment (hS : IsClosed S) (hUS : Disjoint U S) (hu : u ∈ U)
    (hsub : segment ℝ u v ⊆ U ∪ S) (hmeet : (segment ℝ u v ∩ S).Nonempty) :
    ∃ p ∈ segment ℝ u v ∩ S, segment ℝ u p ⊆ segment ℝ u v ∧
      segment ℝ u p \ {p} ⊆ connectedComponentIn U u := by
  set φ : ℝ → Plane := fun t => u + t • (v - u) with hφ
  have hcont : Continuous φ := by fun_prop
  have hseg : segment ℝ u v = φ '' Icc 0 1 := segment_eq_image' ℝ u v
  -- The parameters at which the segment sits on the obstacle.
  set T : Set ℝ := Icc 0 1 ∩ φ ⁻¹' S with hT
  have hTclosed : IsClosed T := isClosed_Icc.inter (hS.preimage hcont)
  have hTne : T.Nonempty := by
    obtain ⟨z, hz, hzS⟩ := hmeet
    rw [hseg] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    exact ⟨t, ht, hzS⟩
  have hTbdd : BddBelow T := ⟨0, fun x hx => hx.1.1⟩
  set t₀ : ℝ := sInf T with ht₀
  have ht₀T : t₀ ∈ T := hTclosed.csInf_mem hTne hTbdd
  have ht₀I : t₀ ∈ Icc (0 : ℝ) 1 := ht₀T.1
  have ht₀S : φ t₀ ∈ S := ht₀T.2
  -- The infimum is positive: the near endpoint is off the obstacle.
  have ht₀pos : 0 < t₀ := by
    rcases ht₀I.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have hmem : φ 0 ∈ S := by rw [h]; exact ht₀S
      have hu' : φ 0 = u := by simp [hφ]
      rw [hu'] at hmem
      exact hUS.ne_of_mem hu hmem rfl
  -- Before the infimum the segment misses the obstacle, so it lies in `U`.
  have hbefore : φ '' Ico 0 t₀ ⊆ U := by
    rintro z ⟨t, ht, rfl⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans ht₀I.2⟩
    have : φ t ∉ S := fun hcon => absurd (csInf_le hTbdd ⟨htI, hcon⟩) (not_le.2 ht.2)
    exact (hsub (hseg ▸ mem_image_of_mem φ htI)).resolve_right this
  have hcomp : φ '' Ico 0 t₀ ⊆ connectedComponentIn U u := by
    refine (isPreconnected_Ico.image φ hcont.continuousOn).subset_connectedComponentIn ?_ hbefore
    exact ⟨0, ⟨le_rfl, ht₀pos⟩, by simp [hφ]⟩
  refine ⟨φ t₀, ⟨hseg ▸ mem_image_of_mem φ ht₀I, ht₀S⟩, ?_, ?_⟩
  · -- The initial piece of the segment is a piece of the segment.
    rw [segment_eq_image' ℝ u (φ t₀), hseg]
    rintro z ⟨θ, hθ, rfl⟩
    refine ⟨θ * t₀, ⟨mul_nonneg hθ.1 ht₀I.1, ?_⟩, ?_⟩
    · nlinarith [hθ.1, hθ.2, ht₀I.1, ht₀I.2]
    · simp only [hφ, add_sub_cancel_left, smul_smul]
  · rintro z ⟨hz, hzne⟩
    rw [mem_singleton_iff] at hzne
    rw [segment_eq_image' ℝ u (φ t₀)] at hz
    obtain ⟨θ, hθ, rfl⟩ := hz
    replace hzne : u + θ • (φ t₀ - u) ≠ φ t₀ := hzne
    change u + θ • (φ t₀ - u) ∈ connectedComponentIn U u
    have hzeq : u + θ • (φ t₀ - u) = φ (θ * t₀) := by
      simp only [hφ, add_sub_cancel_left, smul_smul]
    rw [hzeq] at hzne ⊢
    -- The excluded point is exactly the parameter `1`, so the rest is strictly below `t₀`.
    have hθ1 : θ < 1 := by
      rcases hθ.2.lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [h, one_mul]) hzne
    exact hcomp ⟨θ * t₀, ⟨mul_nonneg hθ.1 ht₀I.1, by nlinarith⟩, rfl⟩

/-- **The first meeting of a polygonal chain with a closed set.** A chain that starts in `U`,
runs inside `U ∪ S` and meets the closed set `S` has an initial piece — again a chain from the
same start — that reaches `S` exactly at its far end and otherwise stays inside the *component*
of `U` carrying the start.

The chain is returned as `u :: ws`, so that "same start" is definitional and no
`List.head` obligation is ever produced. -/
theorem exists_first_meeting (hS : IsClosed S) (hUS : Disjoint U S) :
    ∀ (u : Plane) (vs : List Plane), u ∈ U → poly (u :: vs) ⊆ U ∪ S →
      (poly (u :: vs) ∩ S).Nonempty →
      ∃ (ws : List Plane) (p : Plane), p ∈ poly (u :: vs) ∩ S ∧
        poly (u :: ws) ⊆ poly (u :: vs) ∧
        (u :: ws).getLast (List.cons_ne_nil u ws) = p ∧
        poly (u :: ws) \ {p} ⊆ connectedComponentIn U u
  | u, [], hu, _, hmeet => by
      -- A one-vertex chain carries only its vertex, which is in `U` and so off `S`.
      obtain ⟨z, hz, hzS⟩ := hmeet
      rw [poly_singleton, mem_singleton_iff] at hz
      exact absurd (hz ▸ hzS) (fun h => hUS.ne_of_mem hu h rfl)
  | u, v :: rest, hu, hsub, hmeet => by
      rw [poly_cons_cons] at hsub hmeet ⊢
      by_cases hfirst : (segment ℝ u v ∩ S).Nonempty
      · -- The obstacle is met already on the first segment.
        obtain ⟨p, hp, hpsub, hpcomp⟩ :=
          exists_first_meeting_segment hS hUS hu (hsub.trans' subset_union_left) hfirst
        exact ⟨[p], p, ⟨Or.inl hp.1, hp.2⟩, by rw [poly_pair]; exact hpsub.trans subset_union_left,
          rfl, by rw [poly_pair]; exact hpcomp⟩
      · -- The first segment misses the obstacle, so it is swallowed by the component.
        rw [not_nonempty_iff_eq_empty] at hfirst
        have hempty : ∀ z, z ∈ segment ℝ u v → z ∉ S := fun z hz hzS =>
          Set.eq_empty_iff_forall_notMem.1 hfirst z ⟨hz, hzS⟩
        have hsegU : segment ℝ u v ⊆ U := fun z hz =>
          (hsub (Or.inl hz)).resolve_right (hempty z hz)
        have hsegcomp : segment ℝ u v ⊆ connectedComponentIn U u :=
          (convex_segment u v).isPreconnected.subset_connectedComponentIn
            (left_mem_segment ℝ u v) hsegU
        have hvU : v ∈ U := hsegU (right_mem_segment ℝ u v)
        have hvcomp : connectedComponentIn U v = connectedComponentIn U u :=
          (connectedComponentIn_eq (hsegcomp (right_mem_segment ℝ u v))).symm
        have hrestsub : poly (v :: rest) ⊆ U ∪ S := hsub.trans' subset_union_right
        have hrestmeet : (poly (v :: rest) ∩ S).Nonempty := by
          obtain ⟨z, hz, hzS⟩ := hmeet
          rcases hz with hz | hz
          · exact absurd hzS (hempty z hz)
          · exact ⟨z, hz, hzS⟩
        obtain ⟨ws, p, hp, hwsub, hwlast, hwcomp⟩ :=
          exists_first_meeting hS hUS v rest hvU hrestsub hrestmeet
        refine ⟨v :: ws, p, ⟨Or.inr hp.1, hp.2⟩, ?_, ?_, ?_⟩
        · rw [poly_cons_cons]
          exact union_subset_union_right _ hwsub
        · rw [List.getLast_cons (List.cons_ne_nil v ws)]; exact hwlast
        · rw [poly_cons_cons]
          rintro z ⟨hz | hz, hzne⟩
          · exact hsegcomp hz
          · exact hvcomp ▸ hwcomp ⟨hz, hzne⟩

/-- **The first meeting, as a simple arc.** The initial piece of the chain is re-extracted as a
*simple polygonal arc* from the first meeting point back to the start; it meets `S` only at
that point, and everything else on it stays in the component of `U` carrying the start.

This is the form both consumers want: `lem:accessible-dense` reads off the accessibility of `p`,
and the tripod construction of `thm:jordan` needs the arc itself. -/
theorem exists_arc_to_first_meeting (hS : IsClosed S) (hUS : Disjoint U S) {u : Plane}
    {vs : List Plane} (hu : u ∈ U) (hsub : poly (u :: vs) ⊆ U ∪ S)
    (hmeet : (poly (u :: vs) ∩ S).Nonempty) :
    ∃ p ∈ poly (u :: vs) ∩ S, ∃ P : Set Plane, IsPolygonal P ∧ IsArcBetween P p u ∧
      P ⊆ poly (u :: vs) ∧ P \ {p} ⊆ connectedComponentIn U u := by
  obtain ⟨ws, p, hp, hwsub, hwlast, hwcomp⟩ := exists_first_meeting hS hUS u vs hu hsub hmeet
  have hne : (u :: ws) ≠ [] := List.cons_ne_nil u ws
  have hpY : p ∈ poly (u :: ws) := hwlast ▸ getLast_mem_poly hne
  have huY : u ∈ poly (u :: ws) := head_mem_poly hne
  have hpu : p ≠ u := fun hcon => hUS.ne_of_mem hu (hcon ▸ hp.2) rfl
  obtain ⟨qs, hqs, hqhead, hqlast, hqsub, hqcomp, hqarc⟩ :=
    exists_simple_poly_of_isPolygonal_pinned ⟨u :: ws, rfl⟩ (isConnected_poly hne).2 hpu hpY huY
      hwcomp
  exact ⟨p, hp, poly qs, ⟨qs, rfl⟩, hqarc, hqsub.trans hwsub, hqcomp⟩

/-- The accessibility statement `lem:accessible-dense` produces: the first meeting point is
polygonally accessible from the component of `U` the chain started in. -/
theorem polyAccessible_first_meeting (hS : IsClosed S) (hUS : Disjoint U S) {u : Plane}
    {vs : List Plane} (hu : u ∈ U) (hsub : poly (u :: vs) ⊆ U ∪ S)
    (hmeet : (poly (u :: vs) ∩ S).Nonempty) :
    ∃ p ∈ poly (u :: vs) ∩ S, PolyAccessible (connectedComponentIn U u) p := by
  obtain ⟨ws, p, hp, -, hwlast, hwcomp⟩ := exists_first_meeting hS hUS u vs hu hsub hmeet
  have hpu : p ≠ u := fun hcon => hUS.ne_of_mem hu (hcon ▸ hp.2) rfl
  exact ⟨p, hp, polyAccessible_of_poly' (List.cons_ne_nil u ws) hwlast
    (fun hcon => hpu hcon.symm) hwcomp⟩

/-! ### An accessible point is a limit of the region

The half of `thm:jordan`'s boundary clause that `lem:accessible-dense` supplies: an accessible
point of the curve is in the closure of the region it is accessible from. The access chain is
connected and carries a point of the region, so the accessible point is not isolated on it. -/

/-- **An accessible point off the region lies in its closure.** -/
theorem PolyAccessible.mem_closure {a : Plane} (h : PolyAccessible Ω a) (ha : a ∉ Ω) :
    a ∈ closure Ω := by
  obtain ⟨vs, hvs, hhead, hlast, hint⟩ := h
  refine closure_mono hint ?_
  have haY : a ∈ poly vs := hhead ▸ head_mem_poly hvs
  have hzY : vs.getLast hvs ∈ poly vs := getLast_mem_poly hvs
  have hzne : vs.getLast hvs ≠ a := fun hcon => ha (hcon ▸ hlast)
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_contra hcon
  push Not at hcon
  -- Were `a` isolated on the chain, the ball around it and the complement of `{a}` would
  -- split the chain into two nonempty relatively open pieces — but the chain is connected.
  obtain ⟨w, hwY, hwball, hwne⟩ :=
    (isConnected_poly hvs).2 (Metric.ball a ε) {a}ᶜ Metric.isOpen_ball isOpen_compl_singleton
      (fun z _ => by
        rcases eq_or_ne z a with rfl | hza
        · exact Or.inl (Metric.mem_ball_self hε)
        · exact Or.inr hza)
      ⟨a, haY, Metric.mem_ball_self hε⟩ ⟨vs.getLast hvs, hzY, hzne⟩
  have := hcon w ⟨hwY, hwne⟩
  rw [Metric.mem_ball, dist_comm] at hwball
  exact absurd hwball (not_lt.2 this)

/-! ### The curve with an open subarc deleted

`lem:jordan-circle`'s "two points cut the curve into two arcs" in the form
`lem:accessible-dense` consumes it: the complement *in the curve* of a relatively open subarc
is one closed arc. The proof is the parameter bookkeeping of `Schoenflies/TwoArcs.lean` — no
new topology. -/

/-- **The curve minus an open subarc is the complementary closed arc.** -/
theorem IsLoop.compl_openArc {f : ℝ → Plane} (hf : IsLoop f) {a b : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    f '' I \ f '' Ioo a b = f '' Icc 0 a ∪ f '' Icc b 1 := by
  have halt1 : a < 1 := lt_of_lt_of_le hab hb.2
  have hmI : ∀ m ∈ Ioo a b, m ∈ I ∧ m ≠ 1 := fun m hm =>
    ⟨⟨ha.1.trans hm.1.le, hm.2.le.trans hb.2⟩, ne_of_lt (lt_of_lt_of_le hm.2 hb.2)⟩
  -- No parameter outside `(a, b)` carries a point of the open subarc.
  have hfront : ∀ s ∈ Icc (0 : ℝ) a, f s ∉ f '' Ioo a b := by
    rintro s hs ⟨m, hm, hms⟩
    have hsI : s ∈ I := ⟨hs.1, hs.2.trans ha.2⟩
    have hs1 : s ≠ 1 := ne_of_lt (lt_of_le_of_lt hs.2 halt1)
    have := hf.injective_before_finish (hmI m hm).1 hsI (hmI m hm).2 hs1 hms
    exact absurd (this ▸ hm.1) (not_lt.2 hs.2)
  have hback : ∀ t ∈ Icc b (1 : ℝ), f t ∉ f '' Ioo a b := by
    rintro t ht ⟨m, hm, hms⟩
    have htI : t ∈ I := ⟨hb.1.trans ht.1, ht.2⟩
    rcases eq_or_ne t 1 with rfl | ht1
    · -- The finish carries the start, and the start is strictly before the open subarc.
      have := hf.injective_before_finish (hmI m hm).1 zero_mem_I (hmI m hm).2 one_ne_zero.symm
        (hms.trans hf.closes.symm)
      exact absurd (this ▸ hm.1) (not_lt.2 ha.1)
    · have := hf.injective_before_finish (hmI m hm).1 htI (hmI m hm).2 ht1 hms
      exact absurd (this ▸ hm.2) (not_lt.2 ht.1)
  apply Subset.antisymm
  · rintro z ⟨⟨t, htI, rfl⟩, hz⟩
    rcases le_or_gt t a with h | h
    · exact mem_union_left _ (mem_image_of_mem f ⟨htI.1, h⟩)
    · rcases le_or_gt b t with h' | h'
      · exact mem_union_right _ (mem_image_of_mem f ⟨h', htI.2⟩)
      · exact absurd (mem_image_of_mem f (⟨h, h'⟩ : t ∈ Ioo a b)) hz
  · rintro z (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨mem_image_of_mem f ⟨hs.1, hs.2.trans ha.2⟩, hfront s hs⟩
    · exact ⟨mem_image_of_mem f ⟨hb.1.trans ht.1, ht.2⟩, hback t ht⟩

/-! ### Density of accessible points, `lem:accessible-dense`

The blueprint's proof verbatim: shrink the given relatively open arc to one whose closure is
inside it, delete it from the curve to leave a simple arc, join `x` to a point of another
component in the (connected) complement of that arc by a polygonal chain, and take the first
meeting of the chain with the curve.

The shrinking step is done on parameters. Instead of "an open arc `J₀` with closure inside
`J`" the statement below takes the open subarc `f '' Ioo a b` with `0 < a < b < 1`, which is
already strictly inside the parameter interval; every relatively open piece of the curve
contains such a subarc (`Schoenflies.basic_piece_inside_ball` supplies one inside any ball),
and that is all the blueprint's `J₀` is for. -/

/-- **`lem:accessible-dense`, in the parameter form the proof produces.** Every open subarc
strictly inside the parameter interval carries a point accessible from the component of `x`.

`harc` is `thm:arc-complement`: the complement of a simple arc is connected. -/
theorem exists_polyAccessible_openArc (harc : ∀ A : Set Plane, IsArc A → IsConnected Aᶜ)
    {f : ℝ → Plane} (hf : IsLoop f) {x : Plane} (hx : x ∉ f '' I)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ p ∈ f '' Ioo a b, PolyAccessible (connectedComponentIn (f '' I)ᶜ x) p := by
  have hCurve : IsJordanCurve (f '' I) := ⟨f, hf, rfl⟩
  have haI : a ∈ I := ⟨ha.le, (hab.trans hb).le⟩
  have hbI : b ∈ I := ⟨(ha.trans hab).le, hb.le⟩
  -- The curve minus the open subarc is a simple arc, so its complement is connected.
  set D : Set Plane := f '' Icc 0 a ∪ f '' Icc b 1 with hD
  have hDeq : f '' I \ f '' Ioo a b = D := hf.compl_openArc haI hbI hab
  have hDarc : IsArc D :=
    (hf.outside_IsArcBetween haI hbI (ne_of_lt (hab.trans hb)) (ne_of_lt hb) hab).isArc
  have hDconn : IsConnected Dᶜ := harc D hDarc
  have hDopen : IsOpen Dᶜ := hDarc.isClosed.isOpen_compl
  have hDsub : D ⊆ f '' I := hDeq ▸ sdiff_subset
  have hxD : x ∈ Dᶜ := fun hcon => hx (hDsub hcon)
  -- A point in another component of the complement of the curve.
  obtain ⟨y, hyC, hyne⟩ : ∃ y ∈ (f '' I)ᶜ,
      connectedComponentIn (f '' I)ᶜ y ≠ connectedComponentIn (f '' I)ᶜ x := by
    obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := hCurve.exists_connectedComponentIn_ne
    by_cases h : connectedComponentIn (f '' I)ᶜ u₁ = connectedComponentIn (f '' I)ᶜ x
    · exact ⟨u₂, hu₂, fun hcon => hne (h.trans hcon.symm)⟩
    · exact ⟨u₁, hu₁, h⟩
  have hyD : y ∈ Dᶜ := fun hcon => hyC (hDsub hcon)
  obtain ⟨vs, hvs, hvsub, hvhead, hvlast⟩ :=
    exists_poly_of_isPreconnected hDopen hDconn.isPreconnected hxD hyD
  -- Present the chain as one headed by `x`, which is what the first-meeting lemma consumes.
  have hlist : x :: vs.tail = vs := by rw [← hvhead]; exact List.cons_head_tail hvs
  have hsubC : poly (x :: vs.tail) ⊆ (f '' I)ᶜ ∪ f '' I := fun z _ => em' (z ∈ f '' I)
  have hmeet : (poly (x :: vs.tail) ∩ f '' I).Nonempty := by
    rw [hlist]
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    -- Otherwise the chain avoids the curve, so it lies in one component — but its two ends
    -- were chosen in different ones.
    have hsubcompl : poly vs ⊆ (f '' I)ᶜ := fun z hz hzC =>
      Set.eq_empty_iff_forall_notMem.1 hcon z ⟨hz, hzC⟩
    have hone := (isConnected_poly hvs).2.subset_connectedComponentIn
      (hvhead ▸ head_mem_poly hvs) hsubcompl
    exact hyne (connectedComponentIn_eq (hone (hvlast ▸ getLast_mem_poly hvs))).symm
  obtain ⟨p, hp, hacc⟩ :=
    polyAccessible_first_meeting hCurve.isClosed disjoint_compl_left hx hsubC hmeet
  rw [hlist] at hp
  refine ⟨p, ?_, hacc⟩
  -- The first meeting is off the deleted arc, so it lies on the open subarc.
  by_contra hcon
  exact absurd (hDeq ▸ (⟨hp.2, hcon⟩ : p ∈ f '' I \ f '' Ioo a b)) (hvsub hp.1)

/-- **`lem:accessible-dense` (density of accessible points).** The points of `C` reachable from
`x` by a polygonal arc meeting `C` only at its endpoint are dense in `C`. -/
theorem accessible_dense (harc : ∀ A : Set Plane, IsArc A → IsConnected Aᶜ)
    (hC : IsJordanCurve C) {x : Plane} (hx : x ∉ C) :
    C ⊆ closure {p | p ∈ C ∧ PolyAccessible (connectedComponentIn Cᶜ x) p} := by
  obtain ⟨f, hf, rfl⟩ := hC
  intro z hz
  rw [Metric.mem_closure_iff]
  intro r hr
  obtain ⟨c, d, hzcd, hball⟩ := basic_piece_inside_ball hf.continuousOn hz hr
  obtain ⟨w, hw, -⟩ := hzcd
  -- Trim the basic piece to an open subarc strictly inside the parameter interval.
  have h1 : c < w := hw.1.1
  have h2 : w < d := hw.1.2
  have h3 : (0 : ℝ) ≤ w := hw.2.1
  have h4 : w ≤ 1 := hw.2.2
  have hαβ : max c 0 < min d 1 := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by norm_num⟩⟩
  have hc0 : (0 : ℝ) ≤ max c 0 := le_max_right c 0
  have hd1 : min d 1 ≤ 1 := min_le_right d 1
  have hct : c ≤ max c 0 := le_max_left c 0
  have hdt : min d 1 ≤ d := min_le_left d 1
  set a : ℝ := max c 0 + (min d 1 - max c 0) / 3 with hadef
  set b : ℝ := max c 0 + 2 * (min d 1 - max c 0) / 3 with hbdef
  have ha0 : 0 < a := by rw [hadef]; linarith
  have hab : a < b := by rw [hadef, hbdef]; linarith
  have hb1 : b < 1 := by rw [hbdef]; linarith
  have hsub : Ioo a b ⊆ Ioo c d ∩ I := by
    rintro t ⟨ht1, ht2⟩
    rw [hadef] at ht1
    rw [hbdef] at ht2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨p, hpIoo, hacc⟩ := exists_polyAccessible_openArc harc hf hx ha0 hab hb1
  refine ⟨p, ⟨image_mono (hsub.trans inter_subset_right) hpIoo, hacc⟩, ?_⟩
  rw [dist_comm]
  exact hball (image_mono hsub hpIoo)

/-! ### The tripod at a component

The blueprint builds the three internally disjoint branches from `x_i` to the three terminals
by overlaying the three access arcs, taking a minimal connected spanning subgraph, and reading
off its unique degree-three vertex (`lem:three-leaf-tree`). The construction below reaches the
same object without a graph: join the first two terminals by a *crosscut* — a simple polygonal
arc meeting the curve exactly at its two endpoints (`lem:accessible-endpoints` in crosscut
form) — then run a chain from the third terminal into the region and on to a point of that
crosscut, and take its **first meeting** with the crosscut. That meeting point is the branch
vertex; cutting the crosscut there (`IsArcBetween.exists_split`) supplies the other two
branches.

The output is the same three internally disjoint arcs, with the same two properties every
later step uses: each meets the curve only at its terminal, and two of them meet only at the
branch vertex. -/

/-- **Three internally disjoint arcs from one point of a region to three accessible points of
its complementary set.** The blueprint's `T_i` with its three branches, for `Ω` the `i`-th
component and the three points the terminals `p_{ij}`. -/
theorem exists_tripod (hΩopen : IsOpen Ω) (hΩconn : IsPreconnected Ω)
    (hdisj : Disjoint Ω C) {a b c : Plane} (haC : a ∈ C) (hbC : b ∈ C) (hcC : c ∈ C)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : PolyAccessible Ω a) (hb : PolyAccessible Ω b) (hc : PolyAccessible Ω c) :
    ∃ x ∈ Ω, ∃ Ta Tb Tc : Set Plane,
      IsArcBetween Ta x a ∧ IsArcBetween Tb x b ∧ IsArcBetween Tc x c ∧
        Ta \ {a} ⊆ Ω ∧ Tb \ {b} ⊆ Ω ∧ Tc \ {c} ⊆ Ω ∧
        Ta ∩ Tb ⊆ {x} ∧ Ta ∩ Tc ⊆ {x} ∧ Tb ∩ Tc ⊆ {x} := by
  classical
  -- The crosscut from `a` to `b`.
  obtain ⟨ws, hws, hwhead, hwlast, hwΩ, hwarc, hwC⟩ :=
    exists_crosscut_of_polyAccessible hΩopen hΩconn hdisj hab haC hbC ha hb
  set A : Set Plane := poly ws with hA
  have hAclosed : IsClosed A := (isCompact_poly ws).isClosed
  have hcA : c ∉ A := fun hcon => by
    rcases (hwC ▸ (⟨hcon, hcC⟩ : c ∈ A ∩ C) : c ∈ ({a, b} : Set Plane)) with h | h
    exacts [hac h.symm, hbc h.symm]
  -- The access chain from `c`, continued inside `Ω` to an interior point of the crosscut.
  obtain ⟨cs, hcs, hchead, hclast, hcsub⟩ := hc
  obtain ⟨w, hwmem⟩ := hwarc.nonempty_diff
  have hwΩ' : w ∈ Ω := hwΩ hwmem
  obtain ⟨ls, hls, hlsub, hlhead, hllast⟩ :=
    exists_poly_of_isPreconnected hΩopen hΩconn hclast hwΩ'
  have hcatlist : cs ++ ls = cs ++ cs.getLast hcs :: ls.tail := by
    rw [← hlhead, List.cons_head_tail hls]
  have hcat : poly (cs ++ ls) = poly cs ∪ poly ls := by
    rw [hcatlist, poly_append hcs _ _ rfl, ← hlhead, List.cons_head_tail hls]
  -- The full chain starts at `c`, runs in `Ω ∪ {c}`, and reaches the crosscut.
  have hfullne : cs ++ ls ≠ [] := by simp [hcs]
  have hfullhead : (cs ++ ls).head hfullne = c := by
    rw [List.head_append_of_ne_nil hcs, hchead]
  have hfulllist : c :: (cs ++ ls).tail = cs ++ ls := by
    rw [← hfullhead]; exact List.cons_head_tail hfullne
  set U : Set Plane := (Ω ∪ {c}) \ A with hU
  have hUS : Disjoint U A := disjoint_sdiff_left
  have hcU : c ∈ U := ⟨Or.inr rfl, hcA⟩
  have hfullsub : poly (c :: (cs ++ ls).tail) ⊆ U ∪ A := by
    rw [hfulllist, hcat]
    rintro z hz
    have hzΩ : z ∈ Ω ∪ {c} := by
      rcases hz with hz | hz
      · rcases eq_or_ne z c with rfl | hzc
        · exact Or.inr rfl
        · exact Or.inl (hcsub ⟨hz, hzc⟩)
      · exact Or.inl (hlsub hz)
    rcases em (z ∈ A) with h | h
    · exact Or.inr h
    · exact Or.inl ⟨hzΩ, h⟩
  have hfullmeet : (poly (c :: (cs ++ ls).tail) ∩ A).Nonempty := by
    rw [hfulllist, hcat]
    exact ⟨w, Or.inr (hllast ▸ getLast_mem_poly hls), hwmem.1⟩
  obtain ⟨x, hx, P, -, hParc, -, hPcomp⟩ :=
    exists_arc_to_first_meeting hAclosed hUS hcU hfullsub hfullmeet
  rw [hfulllist, hcat] at hx
  -- The branch vertex is interior to the crosscut.
  have hxU : ∀ z ∈ P, z ≠ x → z ∈ U := fun z hz hzx =>
    connectedComponentIn_subset _ _ (hPcomp ⟨hz, hzx⟩)
  have hxΩ : x ∈ Ω := by
    rcases hx.1 with hz | hz
    · rcases eq_or_ne x c with rfl | hxc
      · exact absurd hx.2 hcA
      · exact hcsub ⟨hz, hxc⟩
    · exact hlsub hz
  have hPC : P ∩ C = {c} := by
    apply Subset.antisymm
    · rintro z ⟨hzP, hzC⟩
      rcases eq_or_ne z x with rfl | hzx
      · exact absurd rfl (hdisj.ne_of_mem hxΩ hzC)
      · rcases (hxU z hzP hzx).1 with h | h
        · exact absurd rfl (hdisj.ne_of_mem h hzC)
        · exact h
    · rintro z rfl; exact ⟨hParc.right_mem, hcC⟩
  have hPΩ : P \ {c} ⊆ Ω := by
    rintro z ⟨hzP, hzc⟩
    rcases eq_or_ne z x with rfl | hzx
    · exact hxΩ
    · exact ((hxU z hzP hzx).1).resolve_right hzc
  have hPA : P ∩ A ⊆ {x} := by
    rintro z ⟨hzP, hzA⟩
    by_contra hzx
    exact (hxU z hzP (fun h => hzx (by rw [h]; rfl))).2 hzA
  -- Cut the crosscut at the branch vertex.
  have hxa : x ≠ a := fun hcon => hdisj.ne_of_mem hxΩ (hcon ▸ haC) rfl
  have hxb : x ≠ b := fun hcon => hdisj.ne_of_mem hxΩ (hcon ▸ hbC) rfl
  obtain ⟨A₁, A₂, hA₁, hA₂, hAcov, hAmeet⟩ := hwarc.exists_split hx.2 hxa hxb
  have hbA₁ : b ∉ A₁ := fun hcon => hxb (by
    have : b ∈ A₁ ∩ A₂ := ⟨hcon, hA₂.right_mem⟩
    rw [hAmeet] at this; exact this.symm)
  have haA₂ : a ∉ A₂ := fun hcon => hxa (by
    have : a ∈ A₁ ∩ A₂ := ⟨hA₁.left_mem, hcon⟩
    rw [hAmeet] at this; exact this.symm)
  have hAΩ : A \ {a, b} ⊆ Ω := hwΩ
  refine ⟨x, hxΩ, A₁, A₂, P, hA₁.reverse, hA₂, hParc, ?_, ?_, hPΩ, ?_, ?_, ?_⟩
  · rintro z ⟨hz, hza⟩
    refine hAΩ ⟨hAcov ▸ mem_union_left _ hz, ?_⟩
    rintro (rfl | rfl)
    exacts [hza rfl, hbA₁ hz]
  · rintro z ⟨hz, hzb⟩
    refine hAΩ ⟨hAcov ▸ mem_union_right _ hz, ?_⟩
    rintro (rfl | rfl)
    exacts [haA₂ hz, hzb rfl]
  · exact hAmeet.subset
  · exact fun z hz => hPA ⟨hz.2, hAcov ▸ mem_union_left _ hz.1⟩
  · exact fun z hz => hPA ⟨hz.2, hAcov ▸ mem_union_right _ hz.1⟩

/-! ### Nine parameter windows

The blueprint chooses the nine terminals `p_{ij}` distinct and then *orders* the three on each
arc `Q_j` to find the middle one `y_j`. Choosing them in nine prescribed, pairwise separated
parameter windows does both jobs at once: distinctness is disjointness of the windows, and the
middle one is always the terminal of the middle index. No order on the curve is ever
constructed.

The windows are `((6j + 2i + 2)/24, (6j + 2i + 3)/24)`, which for `i, j < 3` are nine disjoint
intervals inside `(0, 1)`, ordered lexicographically by `(j, i)`. -/

/-- Nine parameter windows strictly inside `(0, 1)`, in blocks of three: increasing the row
index `i` within a block, or the block index `j`, moves past the end of the current window. -/
theorem exists_windows : ∃ w : Fin 3 → Fin 3 → ℝ,
    (∀ i j, 0 < w i j) ∧ (∀ i j, w i j + 1 / 24 < 1) ∧
      (∀ i j k l : Fin 3, (j = l ∧ i.val < k.val) ∨ j.val < l.val →
        w i j + 1 / 24 ≤ w k l) := by
  refine ⟨fun i j => (6 * (j.val : ℝ) + 2 * (i.val : ℝ) + 2) / 24, ?_, ?_, ?_⟩
  · intro i j
    have h1 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
    linarith
  · intro i j
    have h1 : ((j.val : ℝ)) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
    have h2 : ((i.val : ℝ)) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 i.isLt
    linarith
  · rintro i j k l (⟨rfl, hik⟩ | hjl)
    · have h : ((i.val : ℝ)) + 1 ≤ (k.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hik
      linarith
    · have h : ((j.val : ℝ)) + 1 ≤ (l.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjl
      have h1 : ((i.val : ℝ)) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 i.isLt
      have h2 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
      linarith

/-- Two closed intervals sharing the endpoint `m`, one on each side of it, meet only there. -/
theorem uIcc_inter_uIcc_mid {r s m : ℝ} (hr : r ≤ m) (hs : m ≤ s) :
    uIcc r m ∩ uIcc s m ⊆ {m} := by
  rw [uIcc_of_le hr, uIcc_of_ge hs]
  rintro z ⟨⟨-, h2⟩, ⟨h3, -⟩⟩
  exact le_antisymm h2 h3

/-! ### At most two components

The heart of `thm:jordan`. Three components would give three tripods, whose nine branches,
extended along the curve to the three middle terminals, are a plane `K(3,3)` subdivision —
excluded by `cor:k33-subdivision` (`Graph.IsArcK33.elim`). -/

/-- **Three points of the complement of a Jordan curve cannot lie in three distinct
components.** -/
theorem not_three_components (harc : ∀ A : Set Plane, IsArc A → IsConnected Aᶜ)
    (hC : IsJordanCurve C) {q : Fin 3 → Plane} (hqC : ∀ i, q i ∉ C)
    (hqne : ∀ i k, i ≠ k → connectedComponentIn Cᶜ (q i) ≠ connectedComponentIn Cᶜ (q k)) :
    False := by
  classical
  obtain ⟨f, hf, rfl⟩ := hC
  have hCclosed : IsClosed (f '' I) := IsJordanCurve.isClosed ⟨f, hf, rfl⟩
  set Ω : Fin 3 → Set Plane := fun i => connectedComponentIn (f '' I)ᶜ (q i) with hΩdef
  have hΩopen : ∀ i, IsOpen (Ω i) := fun _ =>
    Plane.isOpen_connectedComponentIn hCclosed.isOpen_compl
  have hΩconn : ∀ i, IsPreconnected (Ω i) := fun _ => isPreconnected_connectedComponentIn
  have hΩdisj : ∀ i, Disjoint (Ω i) (f '' I) := fun i =>
    Set.disjoint_left.2 fun z hz => connectedComponentIn_subset _ _ hz
  have hΩij : ∀ i k, i ≠ k → Disjoint (Ω i) (Ω k) := by
    intro i k hik
    rw [Set.disjoint_left]
    intro z hz hz'
    exact hqne i k hik ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm)
  -- Nine terminals, one per window, each accessible from its own component.
  obtain ⟨w, hw0, hw1, hwstep⟩ := exists_windows
  have key : ∀ i j : Fin 3, ∃ s : ℝ, s ∈ Ioo (w i j) (w i j + 1 / 24) ∧
      PolyAccessible (Ω i) (f s) := by
    intro i j
    obtain ⟨-, ⟨s, hs, rfl⟩, hacc⟩ :=
      exists_polyAccessible_openArc harc hf (hqC i) (hw0 i j)
        (by linarith : w i j < w i j + 1 / 24) (hw1 i j)
    exact ⟨s, hs, hacc⟩
  choose t ht hacc using key
  /- ### Parameter bookkeeping -/
  have hmono : ∀ i j k l : Fin 3, (j = l ∧ i.val < k.val) ∨ j.val < l.val → t i j < t k l :=
    fun i j k l h => lt_of_lt_of_le (ht i j).2 (le_trans (hwstep i j k l h) (ht k l).1.le)
  have htI : ∀ i j, t i j ∈ Ico (0 : ℝ) 1 :=
    fun i j => ⟨((hw0 i j).trans (ht i j).1).le, (ht i j).2.trans (hw1 i j)⟩
  have htI' : ∀ i j, t i j ∈ I := fun i j => ⟨(htI i j).1, (htI i j).2.le⟩
  have hle : ∀ i k j : Fin 3, i.val ≤ k.val → t i j ≤ t k j := by
    intro i k j h
    rcases h.lt_or_eq with h | h
    · exact (hmono i j k j (Or.inl ⟨rfl, h⟩)).le
    · rw [Fin.val_injective h]
  have htinj : ∀ i j k l : Fin 3, t i j = t k l → i = k ∧ j = l := by
    intro i j k l h
    rcases lt_trichotomy j.val l.val with hjl | hjl | hjl
    · exact absurd h (ne_of_lt (hmono i j k l (Or.inr hjl)))
    · have hjl' : j = l := Fin.val_injective hjl
      subst hjl'
      rcases lt_trichotomy i.val k.val with hik | hik | hik
      · exact absurd h (ne_of_lt (hmono i j k j (Or.inl ⟨rfl, hik⟩)))
      · exact ⟨Fin.val_injective hik, rfl⟩
      · exact absurd h.symm (ne_of_lt (hmono k j i j (Or.inl ⟨rfl, hik⟩)))
    · exact absurd h.symm (ne_of_lt (hmono k l i j (Or.inr hjl)))
  have hpC : ∀ i j, f (t i j) ∈ f '' I := fun i j => mem_image_of_mem f (htI' i j)
  have hpinj : ∀ i j k l : Fin 3, f (t i j) = f (t k l) → i = k ∧ j = l :=
    fun i j k l h => htinj i j k l (hf.injOn (htI i j) (htI k l) h)
  -- The block of parameters carrying the three terminals of one arc `Q_j`.
  have htM : ∀ i j : Fin 3, t i j ∈ Icc (t 0 j) (t 2 j) := fun i j =>
    ⟨hle 0 i j (Nat.zero_le _), hle i 2 j (Nat.lt_succ_iff.1 i.isLt)⟩
  have hMIco : ∀ (j : Fin 3), Icc (t 0 j) (t 2 j) ⊆ Ico (0 : ℝ) 1 := fun j s hs =>
    ⟨(htI 0 j).1.trans hs.1, lt_of_le_of_lt hs.2 (htI 2 j).2⟩
  have hMdisj : ∀ j l : Fin 3, j.val < l.val →
      ∀ s ∈ Icc (t 0 j) (t 2 j), ∀ s' ∈ Icc (t 0 l) (t 2 l), s < s' := fun j l h s hs s' hs' =>
    lt_of_le_of_lt hs.2 (lt_of_lt_of_le (hmono 2 j 0 l (Or.inr h)) hs'.1)
  /- ### The three arcs along the curve -/
  have hRparam : ∀ i j : Fin 3, uIcc (t i j) (t 1 j) ⊆ Icc (t 0 j) (t 2 j) := fun i j =>
    uIcc_subset_Icc (htM i j) (htM 1 j)
  have hRC : ∀ i j : Fin 3, f '' uIcc (t i j) (t 1 j) ⊆ f '' I := fun i j =>
    image_mono ((hRparam i j).trans ((hMIco j).trans Ico_subset_Icc_self))
  have hpR : ∀ i j : Fin 3, f (t i j) ∈ f '' uIcc (t i j) (t 1 j) := fun i j =>
    mem_image_of_mem f left_mem_uIcc
  have hRRdisj : ∀ i j k l : Fin 3, j ≠ l →
      f '' uIcc (t i j) (t 1 j) ∩ f '' uIcc (t k l) (t 1 l) = ∅ := by
    intro i j k l hjl
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨⟨s, hs, rfl⟩, s', hs', hz'⟩
    have h1 : s ∈ Icc (t 0 j) (t 2 j) := hRparam i j hs
    have h2 : s' ∈ Icc (t 0 l) (t 2 l) := hRparam k l hs'
    have hss : s' = s := hf.injOn (hMIco l h2) (hMIco j h1) hz'
    rw [hss] at h2
    rcases lt_trichotomy j.val l.val with h | h | h
    · exact absurd (hMdisj j l h s h1 s h2) (lt_irrefl s)
    · exact hjl (Fin.val_injective h)
    · exact absurd (hMdisj l j h s h2 s h1) (lt_irrefl s)
  have hRRmeet : ∀ i j k : Fin 3, i ≠ k →
      f '' uIcc (t i j) (t 1 j) ∩ f '' uIcc (t k j) (t 1 j) ⊆ {f (t 1 j)} := by
    intro i j k hik
    have hord : ∀ c e : Fin 3, c.val < e.val → t c j ≤ t 1 j ∧ t 1 j ≤ t e j := by
      intro c e h
      have he := e.isLt
      exact ⟨hle c 1 j (by omega), hle 1 e j (by omega)⟩
    rintro z ⟨⟨s, hs, rfl⟩, s', hs', hz'⟩
    have hss : s' = s := hf.injOn (hMIco j (hRparam k j hs')) (hMIco j (hRparam i j hs)) hz'
    subst hss
    rcases lt_trichotomy i.val k.val with h | h | h
    · exact mem_singleton_iff.2 (by
        rw [uIcc_inter_uIcc_mid (hord i k h).1 (hord i k h).2 ⟨hs, hs'⟩])
    · exact absurd (Fin.val_injective h) hik
    · exact mem_singleton_iff.2 (by
        rw [uIcc_inter_uIcc_mid (hord k i h).1 (hord k i h).2 ⟨hs', hs⟩])
  /- ### The three tripods -/
  have htri : ∀ i : Fin 3, ∃ xc : Plane, xc ∈ Ω i ∧ ∃ T : Fin 3 → Set Plane,
      (∀ j, IsArcBetween (T j) xc (f (t i j))) ∧ (∀ j, T j \ {f (t i j)} ⊆ Ω i) ∧
        (∀ j l, j ≠ l → T j ∩ T l ⊆ {xc}) := by
    intro i
    have hne : ∀ j l : Fin 3, j ≠ l → f (t i j) ≠ f (t i l) := fun j l hjl hcon =>
      hjl (hpinj i j i l hcon).2
    obtain ⟨xc, hxc, Ta, Tb, Tc, hTa, hTb, hTc, hTa', hTb', hTc', h01, h02, h12⟩ :=
      exists_tripod (hΩopen i) (hΩconn i) (hΩdisj i) (hpC i 0) (hpC i 1) (hpC i 2)
        (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide))
        (hacc i 0) (hacc i 1) (hacc i 2)
    refine ⟨xc, hxc, ![Ta, Tb, Tc], ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> assumption
    · intro j; fin_cases j <;> assumption
    · intro j l hjl
      fin_cases j <;> fin_cases l <;>
        first
          | exact absurd rfl hjl
          | assumption
          | rwa [inter_comm]
  choose xx hxxΩ TT hTTarc hTTsub hTTmeet using htri
  /- ### Assembling the `K(3,3)` -/
  have hTC : ∀ i j, TT i j ∩ f '' I = {f (t i j)} := by
    intro i j
    apply Subset.antisymm
    · rintro z ⟨hz1, hz2⟩
      by_contra hzne
      exact (hΩdisj i).ne_of_mem (hTTsub i j ⟨hz1, hzne⟩) hz2 rfl
    · rintro z rfl
      exact ⟨(hTTarc i j).right_mem, hpC i j⟩
  have hTR : ∀ i j k l : Fin 3, ∀ z ∈ TT i j, z ∈ f '' uIcc (t k l) (t 1 l) →
      z = f (t i j) ∧ f (t i j) ∈ f '' uIcc (t k l) (t 1 l) := by
    intro i j k l z hz hz'
    have hzp : z = f (t i j) := by
      have hmem : z ∈ TT i j ∩ f '' I := ⟨hz, hRC k l hz'⟩
      rw [hTC i j] at hmem
      exact hmem
    exact ⟨hzp, hzp ▸ hz'⟩
  have hTTdisj : ∀ i j k l : Fin 3, i ≠ k → TT i j ∩ TT k l = ∅ := by
    intro i j k l hik
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz1, hz2⟩
    rcases eq_or_ne z (f (t i j)) with rfl | h1
    · have hmem : f (t i j) ∈ TT k l ∩ f '' I := ⟨hz2, hpC i j⟩
      rw [hTC k l] at hmem
      exact hik (hpinj i j k l hmem).1
    · rcases eq_or_ne z (f (t k l)) with rfl | h2
      · have hmem : f (t k l) ∈ TT i j ∩ f '' I := ⟨hz1, hpC k l⟩
        rw [hTC i j] at hmem
        exact hik (hpinj k l i j hmem).1.symm
      · exact (hΩij i k hik).ne_of_mem (hTTsub i j ⟨hz1, h1⟩) (hTTsub k l ⟨hz2, h2⟩) rfl
  -- The nine branch paths: a tripod branch, continued along the curve to the middle terminal.
  have harcP : ∀ i j : Fin 3,
      IsArcBetween (TT i j ∪ f '' uIcc (t i j) (t 1 j)) (xx i) (f (t 1 j)) := by
    intro i j
    rcases eq_or_ne i 1 with rfl | hi1
    · -- The middle terminal *is* the terminal: the arc along the curve degenerates.
      have hdeg : f '' uIcc (t 1 j) (t 1 j) = {f (t 1 j)} := by
        rw [uIcc_self, image_singleton]
      rw [hdeg, union_eq_self_of_subset_right
        (singleton_subset_iff.2 (hTTarc 1 j).right_mem)]
      exact hTTarc 1 j
    · have hne : t i j ≠ t 1 j := fun hcon => hi1 (htinj i j 1 j hcon).1
      have harcR : IsArcBetween (f '' uIcc (t i j) (t 1 j)) (f (t i j)) (f (t 1 j)) :=
        isArcBetween_subarc hf.continuousOn
          (hf.injOn.mono ((hRparam i j).trans (hMIco j)))
          (htI' i j) (htI' 1 j) hne
      refine (hTTarc i j).concatenate harcR (fun z hz hz' => ?_)
      exact (hTR i j i j z hz hz').1
  refine (Graph.IsArcK33.elim (x := xx) (y := fun j => f (t 1 j))
    (P := fun i j => TT i j ∪ f '' uIcc (t i j) (t 1 j)) ?_)
  have hmeetHalf : ∀ i j k l : Fin 3, (i, j) ≠ (k, l) →
      (TT i j ∪ f '' uIcc (t i j) (t 1 j)) ∩ (TT k l ∪ f '' uIcc (t k l) (t 1 l)) ⊆
        ({xx i, f (t 1 j)} : Set Plane) := by
    rintro i j k l hne z ⟨hz1, hz2⟩
    have hRRne : ∀ c e d g : Fin 3, d ≠ g → f (t c d) ∈ f '' uIcc (t e g) (t 1 g) → False :=
      fun c e d g hdg hmem =>
        absurd (hRRdisj c d e g hdg) (Set.nonempty_iff_ne_empty.1 ⟨f (t c d), hpR c d, hmem⟩)
    rcases eq_or_ne i k with rfl | hik
    · have hjl : j ≠ l := fun h => hne (by rw [h])
      rcases hz1 with hz1 | hz1 <;> rcases hz2 with hz2 | hz2
      · exact Or.inl (hTTmeet i j l hjl ⟨hz1, hz2⟩)
      · exact absurd ((hTR i j i l z hz1 hz2).2) (fun h => hRRne i i j l hjl h)
      · exact absurd ((hTR i l i j z hz2 hz1).2) (fun h => hRRne i i l j (Ne.symm hjl) h)
      · exact absurd (hRRdisj i j i l hjl) (Set.nonempty_iff_ne_empty.1 ⟨z, hz1, hz2⟩)
    · rcases hz1 with hz1 | hz1 <;> rcases hz2 with hz2 | hz2
      · exact absurd (hTTdisj i j k l hik) (Set.nonempty_iff_ne_empty.1 ⟨z, hz1, hz2⟩)
      · obtain ⟨hzp, hmem⟩ := hTR i j k l z hz1 hz2
        rcases eq_or_ne j l with rfl | hjl
        · exact Or.inr (by rw [hzp]; exact hRRmeet i j k hik ⟨hpR i j, hmem⟩)
        · exact absurd hmem (fun h => hRRne i k j l hjl h)
      · obtain ⟨hzp, hmem⟩ := hTR k l i j z hz2 hz1
        rcases eq_or_ne j l with rfl | hjl
        · exact Or.inr (by rw [hzp]; exact hRRmeet k j i (Ne.symm hik) ⟨hpR k j, hmem⟩)
        · exact absurd hmem (fun h => hRRne k i l j (Ne.symm hjl) h)
      · rcases eq_or_ne j l with rfl | hjl
        · exact Or.inr (hRRmeet i j k hik ⟨hz1, hz2⟩)
        · exact absurd (hRRdisj i j k l hjl) (Set.nonempty_iff_ne_empty.1 ⟨z, hz1, hz2⟩)
  exact
    { arc := harcP
      x_injective := by
        intro i k hik
        by_contra hne
        exact (hΩij i k hne).ne_of_mem (hxxΩ i) (hik ▸ hxxΩ k) rfl
      y_injective := fun j l h => (hpinj 1 j 1 l h).2
      ne := fun i j hcon =>
        (hΩdisj i).ne_of_mem (hxxΩ i) (hcon ▸ hpC 1 j) rfl
      meet := fun i j k l hne =>
        subset_inter (hmeetHalf i j k l hne)
          (by rw [inter_comm]; exact hmeetHalf k l i j (Ne.symm hne)) }

/-! ### The Jordan curve theorem

Stated as `IsSeparating C`, the predicate `Schoenflies/CrosscutCells.lean` introduces and
`Schoenflies.ClosedPolygon.polygonal_jordan` establishes in the polygonal case. Unfolding it,
that is exactly the blueprint's statement: `inside C` and `outside C` are each a single region,
one bounded and one unbounded (`IsSeparating.isBounded_inside`,
`IsSeparating.not_isBounded_outside`), and both have `C` as boundary. Every consumer written
against the polygonal case therefore applies verbatim. -/

/-- A point of the curve is in the closure of any region it is accessible from — the reverse
inclusion of the boundary clause, packaged for both regions at once. -/
theorem subset_closure_of_accessible_dense
    (harc : ∀ A : Set Plane, IsArc A → IsConnected Aᶜ) (hC : IsJordanCurve C) {x : Plane}
    (hx : x ∉ C) : C ⊆ closure (connectedComponentIn Cᶜ x) := by
  refine (accessible_dense harc hC hx).trans (closure_mono ?_) |>.trans closure_closure.subset
  rintro p ⟨hpC, hacc⟩
  exact hacc.mem_closure fun hcon => absurd hpC (connectedComponentIn_subset _ _ hcon)

/-- **`thm:jordan` (the Jordan curve theorem).** The complement of a Jordan curve has exactly
two regions, one bounded and one unbounded, and both have the curve as their boundary.

`harc` is `thm:arc-complement`. -/
theorem IsJordanCurve.isSeparating (harc : ∀ A : Set Plane, IsArc A → IsConnected Aᶜ)
    (hC : IsJordanCurve C) : IsSeparating C := by
  have hCclosed : IsClosed C := hC.isClosed
  -- The unbounded region is the component of the outside of a large square.
  obtain ⟨base, hbase, hbaseub, hbaseuniq⟩ :=
    exists_unique_unbounded_connectedComponentIn_compl hC.isCompact
  have houtside : Schoenflies.outside C = connectedComponentIn Cᶜ base := by
    apply Subset.antisymm
    · intro z hz
      rw [← hbaseuniq z hz.1 hz.2]
      exact mem_connectedComponentIn hz.1
    · intro z hz
      refine ⟨connectedComponentIn_subset _ _ hz, ?_⟩
      rw [← connectedComponentIn_eq hz]
      exact hbaseub
  -- The complement has a bounded component too: at most one component is unbounded.
  obtain ⟨z₀, hz₀⟩ : (Schoenflies.inside C).Nonempty := by
    obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := hC.exists_connectedComponentIn_ne
    by_cases h₁ : IsBounded (connectedComponentIn Cᶜ u₁)
    · exact ⟨u₁, hu₁, h₁⟩
    · by_cases h₂ : IsBounded (connectedComponentIn Cᶜ u₂)
      · exact ⟨u₂, hu₂, h₂⟩
      · exact absurd ((hbaseuniq u₁ hu₁ h₁).trans (hbaseuniq u₂ hu₂ h₂).symm) hne
  -- Any two points of the bounded part share a component: a third would give three.
  have hsame : ∀ z ∈ Schoenflies.inside C,
      connectedComponentIn Cᶜ z = connectedComponentIn Cᶜ z₀ := by
    intro z hz
    by_contra hne
    -- `z`, `z₀` and the unbounded base would be three distinct components.
    refine not_three_components harc hC (q := ![z, z₀, base]) ?_ ?_
    · intro i; fin_cases i
      exacts [hz.1, hz₀.1, hbase]
    · have hzb : connectedComponentIn Cᶜ z ≠ connectedComponentIn Cᶜ base := fun hcon =>
        hbaseub (hcon ▸ hz.2)
      have hz₀b : connectedComponentIn Cᶜ z₀ ≠ connectedComponentIn Cᶜ base := fun hcon =>
        hbaseub (hcon ▸ hz₀.2)
      intro i k hik
      fin_cases i <;> fin_cases k <;>
        first
          | exact absurd rfl hik
          | exact hne
          | exact hzb
          | exact hz₀b
          | exact Ne.symm hne
          | exact Ne.symm hzb
          | exact Ne.symm hz₀b
  have hinside : Schoenflies.inside C = connectedComponentIn Cᶜ z₀ := by
    refine Subset.antisymm (fun z hz => ?_) (connectedComponentIn_subset_inside hz₀)
    rw [← hsame z hz]
    exact mem_connectedComponentIn hz.1
  refine ⟨hC, ?_, ?_, ?_, ?_⟩
  · rw [hinside]
    exact ⟨⟨z₀, mem_connectedComponentIn hz₀.1⟩, isPreconnected_connectedComponentIn⟩
  · rw [houtside]
    exact ⟨⟨base, mem_connectedComponentIn hbase⟩, isPreconnected_connectedComponentIn⟩
  · apply Subset.antisymm
    · rw [hinside]; exact Plane.frontier_connectedComponentIn_compl_subset hCclosed z₀
    · rw [(Schoenflies.isOpen_inside hCclosed).frontier_eq]
      exact subset_sdiff.2 ⟨hinside ▸ subset_closure_of_accessible_dense harc hC hz₀.1,
        Set.disjoint_left.2 fun z hzC hzin => hzin.1 hzC⟩
  · apply Subset.antisymm
    · rw [houtside]; exact Plane.frontier_connectedComponentIn_compl_subset hCclosed base
    · rw [(Schoenflies.isOpen_outside hCclosed).frontier_eq]
      exact subset_sdiff.2 ⟨houtside ▸ subset_closure_of_accessible_dense harc hC hbase,
        Set.disjoint_left.2 fun z hzC hzout => hzout.1 hzC⟩

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/Jordan.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/ArcCollars.lean ======
section


/-!
# Two-sided collars along a simple polygonal arc

`Schoenflies/CrosscutAtMostTwo.lean` proves Lemma "At most two sides" assuming
`Schoenflies.HasArcCollars`: every compact piece of `D ∩ P` has a two-sided collar inside `D`.
This module discharges that hypothesis for a polygonal arc presented by its vertex list.

## The route: a linear chain, not a cyclic one

`Schoenflies/Strip.lean` builds the collar of blueprint Lemma 1.8 for a `ClosedPolygon`, whose
vertex family is indexed by `ZMod (m + 3)`. The apparatus is redone here on a *linear* index —
route (A) of the three the blueprint's arc case admits. Closing the arc into a polygon (route
(B)) was rejected: it needs a return path from one end of the arc back to the other meeting the
arc only at its ends, and producing one is the two-sided collar of the arc all over again.

Two things change from the cyclic case, and both make the arc case *easier*.

* **There are no sectors at the two extreme vertices.** An edge block already stops short of
  both of its endpoints by the trim `lam`, so the collar of the whole chain of blocks is an open
  neighbourhood of the arc minus two small end caps — which is all that is wanted, because the
  compact piece `K` sits at positive distance from the two endpoints of a crosscut (they are
  outside `D` and `K` is inside).
* **The neighbourhood is open by construction.** The collar of a closed polygon has to contain
  the curve, so `StripData.nbhd` is a union of open sets *plus the carrier*, and
  `StripData.nbhd_eq` is needed to see that it is open. Here `nbhd` is defined outright as the
  union of the vertex balls and the edge tubes; it contains the arc only away from its two ends,
  and there is nothing to prove.

What does **not** change is the germ argument at a corner: `Plane.germs_split'` is applied
exactly as in the cyclic case, with the incoming ray at vertex `i + 1` written `A.back i` and
the outgoing one `A.tang (i + 1)`.

## The one thing left open

`PolyArc` is a *presentation*: a simple polygonal arc given by its vertex list, exactly as
`ClosedPolygon` presents a simple closed polygonal curve. Everything is proved for a `PolyArc`,
and `Schoenflies.polyArc_crosscut_at_most_two` is Lemma "At most two sides" for one with no
hypothesis left standing at all. What is *not* proved is the converse presentation statement:
that a set which happens to be a simple polygonal arc is the carrier of some `PolyArc`. That is
the arc analogue of `Schoenflies.exists_closedPolygon`, which `Schoenflies/Realization.lean`
proves for a Jordan curve; it is normalisation, not geometry.
`Schoenflies.hasArcCollars` therefore carries it as the hypothesis
`Schoenflies.IsPolyArcCarrier`. See the note at the end of the file for the route.

The presentation is checked in both other directions, so neither the structure nor the
hypothesis is vacuous or accidentally false: `Schoenflies.PolyArc.isArcBetween_carrier` and
`Schoenflies.PolyArc.isPolygonal_carrier` say the carrier of a `PolyArc` *is* a simple polygonal
arc, and `Schoenflies.isPolyArcCarrier_segment` exhibits one.

## Blueprint

* `Schoenflies.PolyArc` — a simple polygonal arc presented by its vertex list; the arc analogue
  of `Schoenflies.ClosedPolygon`.
* `Schoenflies.ArcStrip` — the constants of blueprint Lemma 1.8 (b), as a structure: the cone
  radius `R`, the trim `lam`, the half-width `rho`, and the separations they satisfy. The arc
  analogue of `Schoenflies.StripData`, with the two clauses that make the collar fit inside the
  prescribed region and clear of the two endpoints.
* `Schoenflies.ArcStrip.nbhd`, `.sideL`, `.sideR` — the collar `N` and its two tracks `N_L`,
  `N_R` of Lemma 1.8 (b).
* `Schoenflies.ArcStrip.nbhd_diff_carrier`, `.isConnected_sideL`, `.isConnected_sideR`,
  `.sideL_disjoint_sideR`, `.subset_closure_sideL`, `.subset_closure_sideR` — the clauses of
  Lemma 1.8 (b).
* `Schoenflies.exists_arcStrip` — the constants exist. The arc analogue of
  `Schoenflies.exists_stripData_subset`.
* `Schoenflies.ArcStrip.collar`, `Schoenflies.PolyArc.exists_arcCollar`,
  `Schoenflies.PolyArc.hasArcCollars` — Lemma 1.8 (b) itself, as the interface
  `Schoenflies.ArcCollar` that `Schoenflies/CrosscutAtMostTwo.lean` consumes.
* `Schoenflies.PolyArc.isArcBetween_carrier`, `Schoenflies.PolyArc.isPolygonal_carrier` — the
  carrier of a `PolyArc` is a simple polygonal arc between its two extreme vertices.
* `Schoenflies.polyArc_crosscut_at_most_two`,
  `Schoenflies.polyArc_crosscut_components_exhaust` — Lemma "At most two sides" for a polygonal
  arc presented by a vertex list, with no further assumptions.
* `Schoenflies.hasArcCollars`, `Schoenflies.crosscut_at_most_two_of_polyArc`,
  `Schoenflies.crosscut_components_exhaust_of_polyArc` — the same for a *set* `P` presented by
  `Schoenflies.IsPolyArcCarrier`.
* `Schoenflies.segmentPolyArc`, `Schoenflies.isPolyArcCarrier_segment` — a straight crosscut as
  a `PolyArc`, which recovers `Schoenflies.hasArcCollars_segment` as a special case.
-/

open Metric Set

namespace Schoenflies

open Plane

/-! ## Simple polygonal arcs

A polygonal arc is presented by its vertex list `v 0, …, v (n + 1)`; its edges are the `n + 1`
segments `edge i = [v i, v (i + 1)]` for `i ≤ n`, and its *interior* vertices — the ones that
carry a corner, and hence a sector of the collar — are `v 1, …, v n`.

The vertex function is indexed by all of `ℕ` and asked to be injective outright, rather than
injective on `{0, …, n + 1}`. Nothing past `v (n + 1)` is ever looked at except through
`A.tang i` and `A.len i`, which are only well behaved when `v i ≠ v (i + 1)`; asking for global
injectivity buys that for free and removes an `i ≤ n` side condition from every lemma about the
edge frame. It costs a discharger nothing: a finite vertex list is padded to an injective
sequence by any tail of fresh points. -/

/-- A **simple polygonal arc**, presented by its vertex list. The arc runs from `vertex 0` to
`vertex (n + 1)` along the `n + 1` edges `[vertex i, vertex (i + 1)]`, `i ≤ n`. -/
structure PolyArc (n : ℕ) where
  /-- The vertices, in order along the arc. Only `vertex 0, …, vertex (n + 1)` are on it. -/
  vertex : ℕ → Plane
  /-- The vertices are distinct. -/
  vertex_inj : Function.Injective vertex
  /-- Simplicity: an edge meets any other edge only at one of its own endpoints. -/
  edges_meet : ∀ i ≤ n, ∀ j ≤ n, i ≠ j →
    segment ℝ (vertex i) (vertex (i + 1)) ∩ segment ℝ (vertex j) (vertex (j + 1)) ⊆
      {vertex i, vertex (i + 1)}
  /-- No redundant vertex: the two edges at an *interior* vertex are not collinear. The two
  extreme vertices carry no condition, because the collar puts no sector there. -/
  corner : ∀ i < n, det (vertex i - vertex (i + 1)) (vertex (i + 2) - vertex (i + 1)) ≠ 0

/-! ### The turned vector of a reversed direction -/

namespace Plane

/-- Turning the reverse of a vector is the reverse of turning it. -/
theorem perp_neg (u : Plane) : perp (-u) = -perp u := by
  ext k; fin_cases k <;> simp [perp]

end Plane

namespace PolyArc

variable {n : ℕ} (A : PolyArc n) (i j : ℕ) (c t s : ℝ)

/-- The length of edge `i`. -/
noncomputable def len : ℝ := ‖A.vertex (i + 1) - A.vertex i‖

/-- The unit tangent of edge `i`, which is also the outgoing ray at `vertex i`. -/
noncomputable def tang : Plane := dir (A.vertex (i + 1) - A.vertex i)

/-- The incoming ray at `vertex (i + 1)`: the direction back along edge `i`. -/
noncomputable def back : Plane := dir (A.vertex i - A.vertex (i + 1))

/-- The point at progress `t` and signed offset `s` in the frame of edge `i`. -/
noncomputable def off : Plane := A.vertex i + t • A.tang i + s • perp (A.tang i)

/-- The point of edge `i` at distance `c` from its initial vertex. -/
noncomputable def pt : Plane := A.off i c 0

/-- Edge `i` of the arc. -/
def edge : Set Plane := segment ℝ (A.vertex i) (A.vertex (i + 1))

/-- The carrier of the arc: the union of its `n + 1` edges. -/
def carrier : Set Plane := ⋃ i, ⋃ (_ : i ≤ n), A.edge i

variable {A i j c t s}

theorem mem_carrier_iff {x : Plane} : x ∈ A.carrier ↔ ∃ i ≤ n, x ∈ A.edge i := by
  simp only [carrier, Set.mem_iUnion, exists_prop]

theorem edge_subset_carrier (hi : i ≤ n) : A.edge i ⊆ A.carrier :=
  fun _ hx => mem_carrier_iff.2 ⟨i, hi, hx⟩

theorem vertex_ne : A.vertex i ≠ A.vertex (i + 1) := fun h => by
  have := A.vertex_inj h; omega

theorem sub_ne_zero_of_edge : A.vertex (i + 1) - A.vertex i ≠ 0 :=
  sub_ne_zero.2 (vertex_ne (A := A) (i := i)).symm

theorem len_pos : 0 < A.len i := norm_pos_iff.2 sub_ne_zero_of_edge

theorem isDirection_tang : IsDirection (A.tang i) := isDirection_dir sub_ne_zero_of_edge

theorem len_smul_tang : (A.len i) • A.tang i = A.vertex (i + 1) - A.vertex i := by
  rw [tang, dir, smul_smul, len, mul_inv_cancel₀ (norm_ne_zero_iff.2 sub_ne_zero_of_edge),
    one_smul]

theorem vertex_succ_eq : A.vertex (i + 1) = A.vertex i + (A.len i) • A.tang i := by
  rw [len_smul_tang]; module

/-- The incoming ray at `vertex (i + 1)` is the reverse of the tangent of edge `i`. -/
theorem back_eq : A.back i = -A.tang i := by
  rw [back, tang, dir, dir, norm_sub_rev (A.vertex i) (A.vertex (i + 1))]
  module

theorem isDirection_back : IsDirection (A.back i) := by
  rw [back_eq, IsDirection, norm_neg]; exact isDirection_tang.norm

theorem perp_back : perp (A.back i) = -perp (A.tang i) := by
  rw [back_eq, perp_neg]

/-- The corner condition, read on the two unit rays at an interior vertex. -/
theorem det_rays_ne_zero (hi : i < n) : det (A.back i) (A.tang (i + 1)) ≠ 0 := by
  obtain ⟨c₁, hc₁, h₁⟩ := dir_eq_smul (sub_ne_zero.2 (vertex_ne (A := A) (i := i)))
  obtain ⟨c₂, hc₂, h₂⟩ := dir_eq_smul (sub_ne_zero_of_edge (A := A) (i := i + 1))
  rw [back, tang, h₁, h₂, det_smul_left, det_smul_right]
  exact mul_ne_zero hc₁.ne' (mul_ne_zero hc₂.ne' (A.corner i hi))

/-! ### The edge frame -/

theorem off_zero_zero : A.off i 0 0 = A.vertex i := by rw [off]; module

theorem pt_zero : A.pt i 0 = A.vertex i := off_zero_zero

theorem pt_eq : A.pt i c = A.vertex i + c • A.tang i := by rw [pt, off, zero_smul, add_zero]

theorem pt_len : A.pt i (A.len i) = A.vertex (i + 1) := by
  rw [pt_eq, ← vertex_succ_eq]

theorem off_sub_vertex : A.off i t s - A.vertex i = t • A.tang i + s • perp (A.tang i) := by
  rw [off]; module

theorem pt_sub_vertex : A.pt i c - A.vertex i = c • A.tang i := by
  rw [pt, off_sub_vertex, zero_smul, add_zero]

theorem dist_pt_vertex : dist (A.pt i c) (A.vertex i) = |c| := by
  rw [dist_eq_norm, pt_sub_vertex, norm_smul, Real.norm_eq_abs, isDirection_tang.norm, mul_one]

theorem off_sub_vertex_succ :
    A.off i t s - A.vertex (i + 1) = (t - A.len i) • A.tang i + s • perp (A.tang i) := by
  rw [off, vertex_succ_eq]; module

/-- The same difference written in the frame of the incoming ray, which is the form the germ
argument at `vertex (i + 1)` consumes. -/
theorem off_sub_vertex_succ_ray :
    A.off i t s - A.vertex (i + 1) =
      (A.len i - t) • A.back i - s • perp (A.back i) := by
  rw [off_sub_vertex_succ, perp_back, back_eq]
  module

theorem dist_off_vertex_le : dist (A.off i t s) (A.vertex i) ≤ |t| + |s| := by
  rw [dist_eq_norm, off_sub_vertex]
  calc ‖t • A.tang i + s • perp (A.tang i)‖ ≤ ‖t • A.tang i‖ + ‖s • perp (A.tang i)‖ :=
        norm_add_le _ _
    _ = |t| + |s| := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_perp,
          isDirection_tang.norm, mul_one, mul_one]

theorem dist_off_vertex_succ_le :
    dist (A.off i t s) (A.vertex (i + 1)) ≤ |t - A.len i| + |s| := by
  rw [dist_eq_norm, off_sub_vertex_succ]
  calc ‖(t - A.len i) • A.tang i + s • perp (A.tang i)‖
      ≤ ‖(t - A.len i) • A.tang i‖ + ‖s • perp (A.tang i)‖ := norm_add_le _ _
    _ = |t - A.len i| + |s| := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_perp,
          isDirection_tang.norm, mul_one, mul_one]

theorem dist_pt_vertex_succ : dist (A.pt i c) (A.vertex (i + 1)) = |c - A.len i| := by
  rw [pt, dist_eq_norm, off_sub_vertex_succ, zero_smul, add_zero, norm_smul, Real.norm_eq_abs,
    isDirection_tang.norm, mul_one]

theorem dist_off_pt : dist (A.off i t s) (A.pt i t) = |s| := by
  rw [pt, dist_eq_norm, show A.off i t s - A.off i t 0 = s • perp (A.tang i) by
    rw [off, off]; module, norm_smul, Real.norm_eq_abs, norm_perp, isDirection_tang.norm,
    mul_one]

@[simp] theorem coordAlong_off : coordAlong (A.vertex i) (A.tang i) (A.off i t s) = t :=
  coordAlong_param isDirection_tang _ _ _

@[simp] theorem coordAcross_off : coordAcross (A.vertex i) (A.tang i) (A.off i t s) = s :=
  coordAcross_param isDirection_tang _ _ _

/-- Every point is the point of some frame position, so the two coordinates identify it. -/
theorem off_coord (A : PolyArc n) (i : ℕ) (x : Plane) :
    x = A.off i (coordAlong (A.vertex i) (A.tang i) x) (coordAcross (A.vertex i) (A.tang i) x) :=
  frame_decomp isDirection_tang _ _

/-! ### Edges as sets -/

theorem mem_edge_iff {x : Plane} :
    x ∈ A.edge i ↔ ∃ c ∈ Set.Icc (0 : ℝ) (A.len i), x = A.pt i c := by
  rw [edge, segment_eq_image' ℝ]
  constructor
  · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    refine ⟨θ * A.len i, ⟨mul_nonneg hθ0 len_pos.le, ?_⟩, ?_⟩
    · nlinarith [len_pos (A := A) (i := i)]
    · rw [pt_eq, ← len_smul_tang]
      simp [smul_smul]
  · rintro ⟨c, ⟨hc0, hc1⟩, rfl⟩
    refine ⟨c / A.len i, ⟨div_nonneg hc0 len_pos.le, ?_⟩, ?_⟩
    · rw [div_le_one len_pos]; exact hc1
    · rw [pt_eq, ← len_smul_tang]
      simp [smul_smul, div_mul_cancel₀ _ (len_pos (A := A) (i := i)).ne']

theorem pt_mem_edge (hc : c ∈ Set.Icc (0 : ℝ) (A.len i)) : A.pt i c ∈ A.edge i :=
  mem_edge_iff.2 ⟨c, hc, rfl⟩

theorem vertex_mem_edge : A.vertex i ∈ A.edge i := by
  rw [← pt_zero]; exact pt_mem_edge ⟨le_refl _, len_pos.le⟩

theorem vertex_succ_mem_edge : A.vertex (i + 1) ∈ A.edge i := by
  rw [← pt_len]; exact pt_mem_edge ⟨len_pos.le, le_refl _⟩

theorem vertex_mem_carrier (hi : i ≤ n) : A.vertex i ∈ A.carrier :=
  edge_subset_carrier hi vertex_mem_edge

/-- A point of edge `i`, seen from the vertex it leaves, is a nonnegative multiple of the
outgoing ray. -/
theorem mem_edge_sub {x : Plane} (hx : x ∈ A.edge i) :
    ∃ c : ℝ, 0 ≤ c ∧ x - A.vertex i = c • A.tang i := by
  obtain ⟨c, ⟨hc0, _⟩, rfl⟩ := mem_edge_iff.1 hx
  exact ⟨c, hc0, pt_sub_vertex⟩

/-- A point of edge `i`, seen from the vertex it arrives at, is a nonnegative multiple of the
incoming ray there. -/
theorem mem_edge_sub_succ {x : Plane} (hx : x ∈ A.edge i) :
    ∃ c : ℝ, 0 ≤ c ∧ x - A.vertex (i + 1) = c • A.back i := by
  obtain ⟨c, ⟨hc0, hc1⟩, rfl⟩ := mem_edge_iff.1 hx
  refine ⟨A.len i - c, by linarith, ?_⟩
  rw [pt, off_sub_vertex_succ, back_eq, zero_smul, add_zero]
  module

/-- Walking back along the incoming ray from `vertex (i + 1)` traverses edge `i`. -/
theorem vertex_add_smul_back : A.vertex (i + 1) + c • A.back i = A.pt i (A.len i - c) := by
  rw [pt_eq, back_eq, vertex_succ_eq]
  module

theorem mem_edge_of_smul_back (hc0 : 0 ≤ c) (hc1 : c ≤ A.len i) :
    A.vertex (i + 1) + c • A.back i ∈ A.edge i := by
  rw [vertex_add_smul_back]
  exact pt_mem_edge ⟨by linarith, by linarith⟩

theorem mem_edge_of_smul_tang (hc0 : 0 ≤ c) (hc1 : c ≤ A.len i) :
    A.vertex i + c • A.tang i ∈ A.edge i := by
  rw [← pt_eq]; exact pt_mem_edge ⟨hc0, hc1⟩

theorem isCompact_edge : IsCompact (A.edge i) := isCompact_segment _ _

theorem continuous_pt (A : PolyArc n) (i : ℕ) : Continuous (A.pt i) := by
  have h : A.pt i = fun c : ℝ => A.vertex i + c • A.tang i := funext fun _ => pt_eq
  rw [h]
  exact continuous_const.add (continuous_id.smul continuous_const)

/-! ### What simplicity gives -/

/-- **Simplicity, first form.** A vertex lies on no edge but the (at most two) edges incident
to it. -/
theorem vertex_notMem_edge (hi : i ≤ n + 1) (hj : j ≤ n) (h1 : i ≠ j) (h2 : i ≠ j + 1) :
    A.vertex i ∉ A.edge j := by
  intro hx
  rcases Nat.lt_or_ge i (n + 1) with hlt | hge
  · -- `vertex i` is also the initial vertex of edge `i`, which exists.
    have hi' : i ≤ n := by omega
    have hmem : A.vertex i ∈ A.edge j ∩ A.edge i := ⟨hx, vertex_mem_edge⟩
    have hsub := A.edges_meet j hj i hi' (Ne.symm h1) hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsub
    rcases hsub with h | h
    · exact h1 (A.vertex_inj h)
    · exact h2 (A.vertex_inj h)
  · -- `vertex (n + 1)` is the terminal vertex of edge `n`.
    have hin : i = n + 1 := by omega
    subst hin
    have hjn : j ≠ n := fun h => h2 (by omega)
    have hmem : A.vertex (n + 1) ∈ A.edge j ∩ A.edge n := ⟨hx, vertex_succ_mem_edge⟩
    have hsub := A.edges_meet j hj n (le_refl n) hjn hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsub
    rcases hsub with h | h
    · exact h1 (A.vertex_inj h)
    · exact h2 (A.vertex_inj h)

/-- The trimmed core of edge `i`: the points at distance at least `lam` from both endpoints. -/
noncomputable def trimmed (A : PolyArc n) (i : ℕ) (lam : ℝ) : Set Plane :=
  A.pt i '' Set.Icc lam (A.len i - lam)

theorem pt_mem_trimmed {lam : ℝ} (hc : c ∈ Set.Icc lam (A.len i - lam)) :
    A.pt i c ∈ A.trimmed i lam := ⟨c, hc, rfl⟩

theorem isCompact_trimmed {lam : ℝ} : IsCompact (A.trimmed i lam) :=
  isCompact_Icc.image (A.continuous_pt i)

theorem trimmed_subset_edge {lam : ℝ} (hlam : 0 < lam) : A.trimmed i lam ⊆ A.edge i := by
  rintro _ ⟨c, hc, rfl⟩
  exact pt_mem_edge ⟨le_trans hlam.le hc.1, le_trans hc.2 (by linarith)⟩

/-- **Simplicity, second form.** The trimmed core of an edge misses every other edge: the two
common points `edges_meet` allows are the endpoints, and the trim removes them. -/
theorem trimmed_disjoint_edge {lam : ℝ} (hlam : 0 < lam) (hi : i ≤ n) (hj : j ≤ n) (hij : j ≠ i) :
    Disjoint (A.trimmed i lam) (A.edge j) := by
  rw [Set.disjoint_left]
  rintro x ⟨c, hc, rfl⟩ hx
  have hc0 : (0 : ℝ) ≤ c := le_trans hlam.le hc.1
  have hcl : c ≤ A.len i := le_trans hc.2 (by linarith)
  have hmem : A.pt i c ∈ A.edge i ∩ A.edge j := ⟨pt_mem_edge ⟨hc0, hcl⟩, hx⟩
  have hsub := A.edges_meet i hi j hj (Ne.symm hij) hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsub
  rcases hsub with h | h
  · have h0 : |c| = 0 := by rw [← dist_pt_vertex (A := A) (i := i) (c := c), h, dist_self]
    rw [abs_of_nonneg hc0] at h0
    linarith [hc.1]
  · have h0 : |c - A.len i| = 0 := by
      rw [← dist_pt_vertex_succ (A := A) (i := i) (c := c), h, dist_self]
    rw [abs_of_nonpos (by linarith)] at h0
    linarith [hc.2]

/-! ### The four germs at an interior vertex

`Plane.germs_split'` applied at the interior vertex `v (i + 1)`, whose incoming ray is
`A.back i` and whose outgoing ray is `A.tang (i + 1)`. The smallness of the offset is left as a
hypothesis; the block versions supply it from the `germ` field of an `ArcStrip`. -/

theorem off_sub_mem_arcL_start (hi : i < n) (hs : 0 < s)
    (hsm : s * |inner ℝ (A.back i) (A.tang (i + 1))| <
      t * |det (A.back i) (A.tang (i + 1))|) :
    A.off (i + 1) t s - A.vertex (i + 1) ∈ arcCCW (A.tang (i + 1)) (A.back i) := by
  rw [off_sub_vertex]
  exact (germs_split' (det_rays_ne_zero hi) hs hsm).1.2

theorem off_sub_mem_arcR_start (hi : i < n) (hs : s < 0)
    (hsm : (-s) * |inner ℝ (A.back i) (A.tang (i + 1))| <
      t * |det (A.back i) (A.tang (i + 1))|) :
    A.off (i + 1) t s - A.vertex (i + 1) ∈ arcCCW (A.back i) (A.tang (i + 1)) := by
  have h : A.off (i + 1) t s - A.vertex (i + 1) =
      t • A.tang (i + 1) - (-s) • perp (A.tang (i + 1)) := by
    rw [off_sub_vertex]; module
  rw [h]
  exact (germs_split' (det_rays_ne_zero hi) (by linarith) hsm).2.2

theorem off_sub_mem_arcL_finish (hi : i < n) (hs : 0 < s)
    (hsm : s * |inner ℝ (A.back i) (A.tang (i + 1))| <
      (A.len i - t) * |det (A.back i) (A.tang (i + 1))|) :
    A.off i t s - A.vertex (i + 1) ∈ arcCCW (A.tang (i + 1)) (A.back i) := by
  rw [off_sub_vertex_succ_ray]
  exact (germs_split' (det_rays_ne_zero hi) hs hsm).1.1

theorem off_sub_mem_arcR_finish (hi : i < n) (hs : s < 0)
    (hsm : (-s) * |inner ℝ (A.back i) (A.tang (i + 1))| <
      (A.len i - t) * |det (A.back i) (A.tang (i + 1))|) :
    A.off i t s - A.vertex (i + 1) ∈ arcCCW (A.back i) (A.tang (i + 1)) := by
  have h : A.off i t s - A.vertex (i + 1) =
      (A.len i - t) • A.back i + (-s) • perp (A.back i) := by
    rw [off_sub_vertex_succ_ray]; module
  rw [h]
  exact (germs_split' (det_rays_ne_zero hi) (by linarith) hsm).2.1

end PolyArc

/-! ## The constants

`ArcStrip` is the arc analogue of `Schoenflies.StripData`: the blueprint's "choose the blocks so
that consecutive ones overlap and nonadjacent closures are disjoint", with every constant named.
Three fields have no counterpart in the closed case, and they are what makes the collar a collar
*of `K` inside `D`*: `ball_subset` and `tube_subset` put every piece inside the prescribed open
set, and `sep_ends` keeps `K` clear of the two ends of the arc, where the collar has no pieces.

`sep_ends` is not a restriction in the intended application: the two endpoints of a crosscut lie
outside `D` and `K` lies inside, so the distance from `K` to either endpoint is positive and `R`
is chosen below it. -/

/-- The constants of the collar of a compact piece `K` of the simple polygonal arc `A`, inside a
prescribed open set `D`. -/
structure ArcStrip {n : ℕ} (A : PolyArc n) (D K : Set Plane) where
  /-- The radius of the vertex sectors. -/
  R : ℝ
  /-- The distance by which an edge block stops short of each endpoint of its edge. -/
  lam : ℝ
  /-- The half-width of an edge block. -/
  rho : ℝ
  rho_pos : 0 < rho
  rho_lt_lam : rho < lam
  /-- The sectors reach past the ends of the blocks they have to overlap. -/
  two_lam_lt_R : 2 * lam < R
  /-- The blocks are nonempty, with room to spare at both ends. -/
  four_lam_lt_len : ∀ i ≤ n, 4 * lam < A.len i
  /-- A sector does not run past the far end of an incident edge. -/
  R_le_len : ∀ i ≤ n, R ≤ A.len i
  /-- Distinct vertices are `2R` apart, so distinct sectors are disjoint. -/
  sep_vertex : ∀ i ≤ n + 1, ∀ j ≤ n + 1, i ≠ j → 2 * R ≤ dist (A.vertex i) (A.vertex j)
  /-- A vertex is `2R` away from every nonincident edge. -/
  sep_vertex_edge : ∀ i ≤ n + 1, ∀ j ≤ n, i ≠ j → i ≠ j + 1 →
    ∀ y ∈ A.edge j, 2 * R ≤ dist (A.vertex i) y
  /-- The trimmed edge `i` is `2 * rho` away from every other edge. -/
  sep_trim_edge : ∀ i ≤ n, ∀ j ≤ n, j ≠ i → ∀ c ∈ Set.Icc lam (A.len i - lam),
    ∀ y ∈ A.edge j, 2 * rho ≤ dist (A.pt i c) y
  /-- **The vertex-matching threshold**, at the interior vertices only. -/
  germ : ∀ i < n, rho * (1 + |inner ℝ (A.back i) (A.tang (i + 1))|) ≤
    lam * |det (A.back i) (A.tang (i + 1))|
  /-- The sector at an interior vertex is inside the prescribed open set. -/
  ball_subset : ∀ i < n, ball (A.vertex (i + 1)) R ⊆ D
  /-- The block of an edge is inside the prescribed open set: a `rho`-ball about a point of the
  trimmed core is. -/
  tube_subset : ∀ i ≤ n, ∀ c ∈ Set.Icc lam (A.len i - lam), ball (A.pt i c) rho ⊆ D
  /-- The compact piece is inside the arc… -/
  subset_carrier : K ⊆ A.carrier
  /-- …and clear of its two endpoints, where the collar has no pieces. -/
  sep_ends : ∀ x ∈ K, R ≤ dist x (A.vertex 0) ∧ R ≤ dist x (A.vertex (n + 1))

namespace ArcStrip

variable {n : ℕ} {A : PolyArc n} {D K : Set Plane} (S : ArcStrip A D K) {i j k : ℕ} {x : Plane}

theorem lam_pos : 0 < S.lam := lt_trans S.rho_pos S.rho_lt_lam

theorem R_pos : 0 < S.R := by have := S.lam_pos; linarith [S.two_lam_lt_R]

theorem rho_lt_R : S.rho < S.R := by
  have := S.lam_pos; have := S.rho_lt_lam; linarith [S.two_lam_lt_R]

theorem lam_lt_R : S.lam < S.R := by have := S.lam_pos; linarith [S.two_lam_lt_R]

/-! ### The four families of blocks -/

/-- The left block of edge `i`. -/
noncomputable def blockL (i : ℕ) : Set Plane :=
  strip (A.vertex i) (A.tang i) S.lam (A.len i - S.lam) 0 S.rho

/-- The right block of edge `i`. -/
noncomputable def blockR (i : ℕ) : Set Plane :=
  strip (A.vertex i) (A.tang i) S.lam (A.len i - S.lam) (-S.rho) 0

/-- The full tube of edge `i`: the trimmed edge thickened by `rho` on both sides. -/
noncomputable def tube (i : ℕ) : Set Plane :=
  strip (A.vertex i) (A.tang i) S.lam (A.len i - S.lam) (-S.rho) S.rho

/-- The left sector at the interior vertex `vertex (i + 1)`. -/
noncomputable def sectorL (i : ℕ) : Set Plane :=
  cone (A.vertex (i + 1)) (arcCCW (A.tang (i + 1)) (A.back i)) S.R

/-- The right sector at the interior vertex `vertex (i + 1)`. -/
noncomputable def sectorR (i : ℕ) : Set Plane :=
  cone (A.vertex (i + 1)) (arcCCW (A.back i) (A.tang (i + 1))) S.R

/-- The `k`-th link of the left chain: the block of edge `0` to start with, and thereafter the
sector at `vertex k` glued to the block of edge `k`. Consecutive links overlap in the block of
the earlier edge, which is what makes the union connected. -/
noncomputable def chainL (T : ArcStrip A D K) : ℕ → Set Plane
  | 0 => T.blockL 0
  | (k + 1) => T.sectorL k ∪ T.blockL (k + 1)

/-- The `k`-th link of the right chain. -/
noncomputable def chainR (T : ArcStrip A D K) : ℕ → Set Plane
  | 0 => T.blockR 0
  | (k + 1) => T.sectorR k ∪ T.blockR (k + 1)

/-- The left track of the collar. -/
noncomputable def sideL : Set Plane := ⋃ k, ⋃ (_ : k ≤ n), S.chainL k

/-- The right track of the collar. -/
noncomputable def sideR : Set Plane := ⋃ k, ⋃ (_ : k ≤ n), S.chainR k

/-- The collar: the union of the edge tubes and the balls about the interior vertices. Unlike
the closed case it is *not* a neighbourhood of the whole arc — it stops short of the two
endpoints — and it is manifestly open. -/
noncomputable def nbhd : Set Plane :=
  (⋃ i, ⋃ (_ : i ≤ n), S.tube i) ∪ (⋃ i, ⋃ (_ : i < n), ball (A.vertex (i + 1)) S.R)

theorem mem_blockL_iff : x ∈ S.blockL i ↔
    S.lam < coordAlong (A.vertex i) (A.tang i) x ∧
      coordAlong (A.vertex i) (A.tang i) x < A.len i - S.lam ∧
      0 < coordAcross (A.vertex i) (A.tang i) x ∧
      coordAcross (A.vertex i) (A.tang i) x < S.rho := Iff.rfl

theorem mem_blockR_iff : x ∈ S.blockR i ↔
    S.lam < coordAlong (A.vertex i) (A.tang i) x ∧
      coordAlong (A.vertex i) (A.tang i) x < A.len i - S.lam ∧
      -S.rho < coordAcross (A.vertex i) (A.tang i) x ∧
      coordAcross (A.vertex i) (A.tang i) x < 0 := Iff.rfl

theorem mem_tube_iff : x ∈ S.tube i ↔
    S.lam < coordAlong (A.vertex i) (A.tang i) x ∧
      coordAlong (A.vertex i) (A.tang i) x < A.len i - S.lam ∧
      -S.rho < coordAcross (A.vertex i) (A.tang i) x ∧
      coordAcross (A.vertex i) (A.tang i) x < S.rho := Iff.rfl

theorem mem_blockL_off {t s : ℝ} : A.off i t s ∈ S.blockL i ↔
    S.lam < t ∧ t < A.len i - S.lam ∧ 0 < s ∧ s < S.rho := by
  rw [mem_blockL_iff, PolyArc.coordAlong_off, PolyArc.coordAcross_off]

theorem mem_blockR_off {t s : ℝ} : A.off i t s ∈ S.blockR i ↔
    S.lam < t ∧ t < A.len i - S.lam ∧ -S.rho < s ∧ s < 0 := by
  rw [mem_blockR_iff, PolyArc.coordAlong_off, PolyArc.coordAcross_off]

theorem mem_tube_off {t s : ℝ} : A.off i t s ∈ S.tube i ↔
    S.lam < t ∧ t < A.len i - S.lam ∧ -S.rho < s ∧ s < S.rho := by
  rw [mem_tube_iff, PolyArc.coordAlong_off, PolyArc.coordAcross_off]

theorem isOpen_blockL : IsOpen (S.blockL i) := isOpen_strip _ _ _ _ _ _
theorem isOpen_blockR : IsOpen (S.blockR i) := isOpen_strip _ _ _ _ _ _
theorem isOpen_tube : IsOpen (S.tube i) := isOpen_strip _ _ _ _ _ _
theorem isOpen_sectorL : IsOpen (S.sectorL i) := isOpen_cone (isOpen_arcCCW _ _)
theorem isOpen_sectorR : IsOpen (S.sectorR i) := isOpen_cone (isOpen_arcCCW _ _)

theorem convex_blockL : Convex ℝ (S.blockL i) := convex_strip _ _ _ _ _ _
theorem convex_blockR : Convex ℝ (S.blockR i) := convex_strip _ _ _ _ _ _

theorem isConnected_sectorL (hi : i < n) : IsConnected (S.sectorL i) :=
  isConnected_cone_arcCCW _
    (by rw [det_comm]; exact neg_ne_zero.2 (PolyArc.det_rays_ne_zero hi)) S.R_pos

theorem isConnected_sectorR (hi : i < n) : IsConnected (S.sectorR i) :=
  isConnected_cone_arcCCW _ (PolyArc.det_rays_ne_zero hi) S.R_pos

theorem blockL_subset_tube : S.blockL i ⊆ S.tube i := fun _ hy =>
  ⟨hy.1, hy.2.1, by linarith [S.rho_pos, hy.2.2.1], hy.2.2.2⟩

theorem blockR_subset_tube : S.blockR i ⊆ S.tube i := fun _ hy =>
  ⟨hy.1, hy.2.1, hy.2.2.1, by linarith [S.rho_pos, hy.2.2.2]⟩

theorem sectorL_subset_ball : S.sectorL i ⊆ ball (A.vertex (i + 1)) S.R := cone_subset_ball
theorem sectorR_subset_ball : S.sectorR i ⊆ ball (A.vertex (i + 1)) S.R := cone_subset_ball

/-- The foot of the perpendicular from a point of a tube lies on the trimmed edge, within `rho`
of the point. -/
theorem exists_foot (h : x ∈ S.tube i) :
    ∃ c ∈ Set.Icc S.lam (A.len i - S.lam), dist x (A.pt i c) < S.rho := by
  obtain ⟨h1, h2, h3, h4⟩ := S.mem_tube_iff.1 h
  refine ⟨coordAlong (A.vertex i) (A.tang i) x, ⟨h1.le, h2.le⟩, ?_⟩
  rw [PolyArc.pt_eq, dist_foot PolyArc.isDirection_tang, abs_lt]
  exact ⟨h3, h4⟩

theorem pt_mem_edge_of_trim {c : ℝ} (hc : c ∈ Set.Icc S.lam (A.len i - S.lam)) :
    A.pt i c ∈ A.edge i :=
  PolyArc.pt_mem_edge ⟨le_trans S.lam_pos.le hc.1, le_trans hc.2 (by linarith [S.lam_pos])⟩

/-! ### The germ argument at an interior vertex -/

/-- The threshold hypothesis, specialised to a point of a block. -/
theorem germ_ineq (hi : i < n) {t s : ℝ} (ht : S.lam < t) (hs0 : 0 < s) (hs : s < S.rho) :
    s * |inner ℝ (A.back i) (A.tang (i + 1))| < t * |det (A.back i) (A.tang (i + 1))| := by
  have hd : 0 < |det (A.back i) (A.tang (i + 1))| := abs_pos.2 (PolyArc.det_rays_ne_zero hi)
  have habs : (0 : ℝ) ≤ |inner ℝ (A.back i) (A.tang (i + 1))| := abs_nonneg _
  have h1 : s * |inner ℝ (A.back i) (A.tang (i + 1))| ≤
      s * (1 + |inner ℝ (A.back i) (A.tang (i + 1))|) := by nlinarith
  have h2 : s * (1 + |inner ℝ (A.back i) (A.tang (i + 1))|) <
      S.rho * (1 + |inner ℝ (A.back i) (A.tang (i + 1))|) := by nlinarith
  have h3 := S.germ i hi
  nlinarith

/-- A point of the left block of edge `i + 1`, seen from the interior vertex it leaves, is in the
left arc there. -/
theorem blockL_sub_mem_arcL_start (hi : i < n) (h : x ∈ S.blockL (i + 1)) :
    x - A.vertex (i + 1) ∈ arcCCW (A.tang (i + 1)) (A.back i) := by
  obtain ⟨h1, h2, h3, h4⟩ := S.mem_blockL_iff.1 h
  rw [PolyArc.off_coord A (i + 1) x]
  exact PolyArc.off_sub_mem_arcL_start hi h3 (S.germ_ineq hi h1 h3 h4)

/-- A point of the left block of edge `i`, seen from the interior vertex it arrives at. -/
theorem blockL_sub_mem_arcL_finish (hi : i < n) (h : x ∈ S.blockL i) :
    x - A.vertex (i + 1) ∈ arcCCW (A.tang (i + 1)) (A.back i) := by
  obtain ⟨h1, h2, h3, h4⟩ := S.mem_blockL_iff.1 h
  rw [PolyArc.off_coord A i x]
  exact PolyArc.off_sub_mem_arcL_finish hi h3
    (S.germ_ineq hi (by linarith) h3 h4)

theorem blockR_sub_mem_arcR_start (hi : i < n) (h : x ∈ S.blockR (i + 1)) :
    x - A.vertex (i + 1) ∈ arcCCW (A.back i) (A.tang (i + 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := S.mem_blockR_iff.1 h
  rw [PolyArc.off_coord A (i + 1) x]
  exact PolyArc.off_sub_mem_arcR_start hi h4
    (S.germ_ineq hi h1 (by linarith) (by linarith))

theorem blockR_sub_mem_arcR_finish (hi : i < n) (h : x ∈ S.blockR i) :
    x - A.vertex (i + 1) ∈ arcCCW (A.back i) (A.tang (i + 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := S.mem_blockR_iff.1 h
  rw [PolyArc.off_coord A i x]
  exact PolyArc.off_sub_mem_arcR_finish hi h4
    (S.germ_ineq hi (by linarith) (by linarith) (by linarith))

end ArcStrip

/-! ### Two shapes of bounded union

Both tracks and the collar are unions over an initial segment of `ℕ`. These two rewrites are the
only interface to that indexing. -/

theorem mem_iUnion_le_nat {α : Type*} {F : ℕ → Set α} {m : ℕ} {x : α} :
    x ∈ (⋃ i, ⋃ (_ : i ≤ m), F i) ↔ ∃ i ≤ m, x ∈ F i := by
  simp only [Set.mem_iUnion, exists_prop]

theorem mem_iUnion_lt_nat {α : Type*} {F : ℕ → Set α} {m : ℕ} {x : α} :
    x ∈ (⋃ i, ⋃ (_ : i < m), F i) ↔ ∃ i < m, x ∈ F i := by
  simp only [Set.mem_iUnion, exists_prop]

namespace ArcStrip

variable {n : ℕ} {A : PolyArc n} {D K : Set Plane} (S : ArcStrip A D K) {i j k : ℕ} {x : Plane}

/-! ### Nonadjacent blocks are disjoint

Every step is one of the separation hypotheses of `ArcStrip` against one of the two containments
`exists_foot` and `sectorL_subset_ball`. -/

/-- A tube misses every edge but its own. -/
theorem tube_notMem_edge (hi : i ≤ n) (hj : j ≤ n) (hji : j ≠ i) (h : x ∈ S.tube i) :
    x ∉ A.edge j := by
  intro hx
  obtain ⟨c, hc, hd⟩ := S.exists_foot h
  have := S.sep_trim_edge i hi j hj hji c hc x hx
  rw [dist_comm] at hd
  linarith [S.rho_pos]

/-- A block misses its own edge, because its points have nonzero offset. -/
theorem block_notMem_own_edge (h : x ∈ S.blockL i ∪ S.blockR i) : x ∉ A.edge i := by
  intro hx
  obtain ⟨c, -, rfl⟩ := PolyArc.mem_edge_iff.1 hx
  have hzero : coordAcross (A.vertex i) (A.tang i) (A.pt i c) = 0 := by
    rw [PolyArc.pt]; exact PolyArc.coordAcross_off
  rcases h with h | h
  · have hpos := (S.mem_blockL_iff.1 h).2.2.1
    rw [hzero] at hpos; exact lt_irrefl 0 hpos
  · have hneg := (S.mem_blockR_iff.1 h).2.2.2
    rw [hzero] at hneg; exact lt_irrefl 0 hneg

theorem block_notMem_carrier (hi : i ≤ n) (h : x ∈ S.blockL i ∪ S.blockR i) : x ∉ A.carrier := by
  intro hx
  obtain ⟨j, hj, hxj⟩ := PolyArc.mem_carrier_iff.1 hx
  by_cases hij : j = i
  · exact S.block_notMem_own_edge h (hij ▸ hxj)
  · have htube : x ∈ S.tube i :=
      h.elim (fun h => S.blockL_subset_tube h) (fun h => S.blockR_subset_tube h)
    exact S.tube_notMem_edge hi hj hij htube hxj

/-- A tube stays out of the sectors at every vertex other than its edge's own two. -/
theorem tube_notMem_ball_vertex (hi : i ≤ n) (hj : j ≤ n + 1) (hj1 : j ≠ i) (hj2 : j ≠ i + 1)
    (h : x ∈ S.tube i) : x ∉ ball (A.vertex j) S.R := by
  intro hx
  obtain ⟨c, hc, hd⟩ := S.exists_foot h
  have hsep := S.sep_vertex_edge j hj i hi hj1 hj2 _ (S.pt_mem_edge_of_trim hc)
  have h1 : dist (A.vertex j) (A.pt i c) ≤ dist (A.vertex j) x + dist x (A.pt i c) :=
    dist_triangle _ _ _
  rw [mem_ball, dist_comm] at hx
  linarith [S.rho_lt_R]

/-- A sector misses every edge that is not incident to its vertex. -/
theorem sector_notMem_far_edge (hi : i ≤ n + 1) (hj : j ≤ n) (h1 : i ≠ j) (h2 : i ≠ j + 1)
    (h : x ∈ ball (A.vertex i) S.R) : x ∉ A.edge j := by
  intro hx
  have := S.sep_vertex_edge i hi j hj h1 h2 x hx
  rw [mem_ball, dist_comm] at h
  linarith [S.R_pos]

/-- A sector misses the two edges incident to its vertex: their points lie on the two bounding
rays, and the arcs are open. -/
theorem sectorL_notMem_carrier (hi : i < n) (h : x ∈ S.sectorL i) : x ∉ A.carrier := by
  intro hx
  obtain ⟨j, hj, hxj⟩ := PolyArc.mem_carrier_iff.1 hx
  by_cases hji : j = i
  · rw [hji] at hxj
    obtain ⟨c, hc, he⟩ := PolyArc.mem_edge_sub_succ hxj
    exact ((notMem_arcCCW_smul (A.back i) (A.tang (i + 1)) hc).2) (he ▸ h.1)
  by_cases hjs : j = i + 1
  · rw [hjs] at hxj
    obtain ⟨c, hc, he⟩ := PolyArc.mem_edge_sub hxj
    exact ((notMem_arcCCW_smul (A.tang (i + 1)) (A.back i) hc).1) (he ▸ h.1)
  · exact S.sector_notMem_far_edge (by omega) hj (fun he => hjs he.symm)
      (fun he => hji (by omega)) h.2 hxj

theorem sectorR_notMem_carrier (hi : i < n) (h : x ∈ S.sectorR i) : x ∉ A.carrier := by
  intro hx
  obtain ⟨j, hj, hxj⟩ := PolyArc.mem_carrier_iff.1 hx
  by_cases hji : j = i
  · rw [hji] at hxj
    obtain ⟨c, hc, he⟩ := PolyArc.mem_edge_sub_succ hxj
    exact ((notMem_arcCCW_smul (A.back i) (A.tang (i + 1)) hc).1) (he ▸ h.1)
  by_cases hjs : j = i + 1
  · rw [hjs] at hxj
    obtain ⟨c, hc, he⟩ := PolyArc.mem_edge_sub hxj
    exact ((notMem_arcCCW_smul (A.tang (i + 1)) (A.back i) hc).2) (he ▸ h.1)
  · exact S.sector_notMem_far_edge (by omega) hj (fun he => hjs he.symm)
      (fun he => hji (by omega)) h.2 hxj

/-! ### The two tracks, as sets -/

theorem blockL_subset_chainL (k : ℕ) : S.blockL k ⊆ S.chainL k := by
  cases k with
  | zero => exact subset_rfl
  | succ k => exact subset_union_right

theorem blockR_subset_chainR (k : ℕ) : S.blockR k ⊆ S.chainR k := by
  cases k with
  | zero => exact subset_rfl
  | succ k => exact subset_union_right

theorem mem_sideL_iff :
    x ∈ S.sideL ↔ (∃ i ≤ n, x ∈ S.blockL i) ∨ (∃ i < n, x ∈ S.sectorL i) := by
  rw [sideL, mem_iUnion_le_nat]
  constructor
  · rintro ⟨k, hk, hxk⟩
    cases k with
    | zero => exact Or.inl ⟨0, Nat.zero_le n, hxk⟩
    | succ k =>
        rcases hxk with h | h
        · exact Or.inr ⟨k, by omega, h⟩
        · exact Or.inl ⟨k + 1, hk, h⟩
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · exact ⟨i, hi, S.blockL_subset_chainL i h⟩
    · exact ⟨i + 1, by omega, Or.inl h⟩

theorem mem_sideR_iff :
    x ∈ S.sideR ↔ (∃ i ≤ n, x ∈ S.blockR i) ∨ (∃ i < n, x ∈ S.sectorR i) := by
  rw [sideR, mem_iUnion_le_nat]
  constructor
  · rintro ⟨k, hk, hxk⟩
    cases k with
    | zero => exact Or.inl ⟨0, Nat.zero_le n, hxk⟩
    | succ k =>
        rcases hxk with h | h
        · exact Or.inr ⟨k, by omega, h⟩
        · exact Or.inl ⟨k + 1, hk, h⟩
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · exact ⟨i, hi, S.blockR_subset_chainR i h⟩
    · exact ⟨i + 1, by omega, Or.inl h⟩

theorem blockL_subset_sideL (hi : i ≤ n) : S.blockL i ⊆ S.sideL :=
  fun _ h => S.mem_sideL_iff.2 (Or.inl ⟨i, hi, h⟩)

theorem blockR_subset_sideR (hi : i ≤ n) : S.blockR i ⊆ S.sideR :=
  fun _ h => S.mem_sideR_iff.2 (Or.inl ⟨i, hi, h⟩)

theorem sectorL_subset_sideL (hi : i < n) : S.sectorL i ⊆ S.sideL :=
  fun _ h => S.mem_sideL_iff.2 (Or.inr ⟨i, hi, h⟩)

theorem sectorR_subset_sideR (hi : i < n) : S.sectorR i ⊆ S.sideR :=
  fun _ h => S.mem_sideR_iff.2 (Or.inr ⟨i, hi, h⟩)

theorem sideL_disjoint_carrier : Disjoint S.sideL A.carrier := by
  rw [Set.disjoint_left]
  intro y hy hc
  rcases S.mem_sideL_iff.1 hy with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
  · exact S.block_notMem_carrier hi (Or.inl h) hc
  · exact S.sectorL_notMem_carrier hi h hc

theorem sideR_disjoint_carrier : Disjoint S.sideR A.carrier := by
  rw [Set.disjoint_left]
  intro y hy hc
  rcases S.mem_sideR_iff.1 hy with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
  · exact S.block_notMem_carrier hi (Or.inr h) hc
  · exact S.sectorR_notMem_carrier hi h hc

theorem sideL_subset_nbhd : S.sideL ⊆ S.nbhd := by
  intro y hy
  rcases S.mem_sideL_iff.1 hy with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
  · exact Or.inl (mem_iUnion_le_nat.2 ⟨i, hi, S.blockL_subset_tube h⟩)
  · exact Or.inr (mem_iUnion_lt_nat.2 ⟨i, hi, S.sectorL_subset_ball h⟩)

theorem sideR_subset_nbhd : S.sideR ⊆ S.nbhd := by
  intro y hy
  rcases S.mem_sideR_iff.1 hy with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
  · exact Or.inl (mem_iUnion_le_nat.2 ⟨i, hi, S.blockR_subset_tube h⟩)
  · exact Or.inr (mem_iUnion_lt_nat.2 ⟨i, hi, S.sectorR_subset_ball h⟩)

/-! ### The collar minus the arc is exactly the two tracks -/

/-- **A vertex ball minus the arc is covered by the two sectors at that vertex.** A point of the
ball off the arc points in some direction from the vertex; that direction is either one of the
two incident rays — and then the point is *on* the incident edge, because `R_le_len` says the
sector does not run past the far end — or on one of the two arcs, and then the point is in the
corresponding sector. -/
theorem ball_diff_carrier_subset (hi : i < n) :
    ball (A.vertex (i + 1)) S.R \ A.carrier ⊆ S.sectorL i ∪ S.sectorR i := by
  rintro y ⟨hy, hyc⟩
  have hne : y - A.vertex (i + 1) ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    exact hyc (h ▸ PolyArc.vertex_mem_carrier (i := i + 1) (by omega))
  rcases mem_ray_or_mem_arcCCW' (PolyArc.det_rays_ne_zero hi) hne with
    ⟨c, hc, hcy⟩ | ⟨c, hc, hcy⟩ | harc | harc
  · -- Back along the incoming edge: the point lies on edge `i`.
    refine absurd ?_ hyc
    have hd : dist y (A.vertex (i + 1)) = c := by
      rw [dist_eq_norm, hcy, norm_smul, Real.norm_eq_abs,
        (PolyArc.isDirection_back (A := A) (i := i)).norm, mul_one, abs_of_pos hc]
    rw [mem_ball, hd] at hy
    have hy' : y = A.vertex (i + 1) + c • A.back i := by rw [← hcy]; module
    rw [hy']
    exact PolyArc.edge_subset_carrier (by omega)
      (PolyArc.mem_edge_of_smul_back hc.le (le_trans hy.le (S.R_le_len i (by omega))))
  · -- Out along the outgoing edge: the point lies on edge `i + 1`.
    refine absurd ?_ hyc
    have hd : dist y (A.vertex (i + 1)) = c := by
      rw [dist_eq_norm, hcy, norm_smul, Real.norm_eq_abs,
        (PolyArc.isDirection_tang (A := A) (i := i + 1)).norm, mul_one, abs_of_pos hc]
    rw [mem_ball, hd] at hy
    have hy' : y = A.vertex (i + 1) + c • A.tang (i + 1) := by rw [← hcy]; module
    rw [hy']
    exact PolyArc.edge_subset_carrier (by omega)
      (PolyArc.mem_edge_of_smul_tang hc.le (le_trans hy.le (S.R_le_len (i + 1) (by omega))))
  · exact Or.inr ⟨harc, hy⟩
  · exact Or.inl ⟨harc, hy⟩

/-- **A tube minus the arc is its two blocks.** -/
theorem tube_diff_carrier_subset (hi : i ≤ n) :
    S.tube i \ A.carrier ⊆ S.blockL i ∪ S.blockR i := by
  rintro y ⟨⟨h1, h2, h3, h4⟩, hyc⟩
  rcases lt_trichotomy (coordAcross (A.vertex i) (A.tang i) y) 0 with h | h | h
  · exact Or.inr (S.mem_blockR_iff.2 ⟨h1, h2, h3, h⟩)
  · refine absurd ?_ hyc
    have hy0 : y = A.pt i (coordAlong (A.vertex i) (A.tang i) y) := by
      rw [PolyArc.pt, ← h]; exact PolyArc.off_coord A i y
    rw [hy0]
    exact PolyArc.edge_subset_carrier hi (PolyArc.pt_mem_edge
      ⟨by linarith [S.lam_pos], by linarith [S.lam_pos]⟩)
  · exact Or.inl (S.mem_blockL_iff.2 ⟨h1, h2, h, h4⟩)

/-- **Lemma 1.8 (b), the set equality.** Removing the arc from the collar leaves exactly the two
labelled tracks. -/
theorem nbhd_diff_carrier : S.nbhd \ A.carrier = S.sideL ∪ S.sideR := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro y ⟨hy, hyc⟩
    rcases hy with hy | hy
    · obtain ⟨i, hi, hyi⟩ := mem_iUnion_le_nat.1 hy
      rcases S.tube_diff_carrier_subset hi ⟨hyi, hyc⟩ with h | h
      · exact Or.inl (S.blockL_subset_sideL hi h)
      · exact Or.inr (S.blockR_subset_sideR hi h)
    · obtain ⟨i, hi, hyi⟩ := mem_iUnion_lt_nat.1 hy
      rcases S.ball_diff_carrier_subset hi ⟨hyi, hyc⟩ with h | h
      · exact Or.inl (S.sectorL_subset_sideL hi h)
      · exact Or.inr (S.sectorR_subset_sideR hi h)
  · rintro y (hy | hy)
    · exact ⟨S.sideL_subset_nbhd hy, fun hc => Set.disjoint_left.1 S.sideL_disjoint_carrier hy hc⟩
    · exact ⟨S.sideR_subset_nbhd hy, fun hc => Set.disjoint_left.1 S.sideR_disjoint_carrier hy hc⟩

theorem isOpen_nbhd : IsOpen S.nbhd :=
  (isOpen_iUnion fun _ => isOpen_iUnion fun _ => S.isOpen_tube).union
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball)

/-- **The collar is inside the prescribed open set.** -/
theorem nbhd_subset : S.nbhd ⊆ D := by
  rintro y (hy | hy)
  · obtain ⟨i, hi, hyi⟩ := mem_iUnion_le_nat.1 hy
    obtain ⟨c, hc, hd⟩ := S.exists_foot hyi
    exact S.tube_subset i hi c hc (mem_ball.2 hd)
  · obtain ⟨i, hi, hyi⟩ := mem_iUnion_lt_nat.1 hy
    exact S.ball_subset i hi hyi

end ArcStrip

/-! ## Chaining a linear family

The union of the left pieces is connected because consecutive pieces overlap. Unlike the cyclic
case there is no closing overlap to discard: the chain `0, 1, …, N` is exactly the spanning tree
of the overlap graph. -/

/-- A family of connected sets indexed by an initial segment of `ℕ`, in which every member meets
its successor, has connected union. -/
theorem isConnected_iUnion_chain {α : Type*} [TopologicalSpace α] {F : ℕ → Set α} :
    ∀ N : ℕ, (∀ k ≤ N, IsConnected (F k)) → (∀ k < N, (F k ∩ F (k + 1)).Nonempty) →
      IsConnected (⋃ k, ⋃ (_ : k ≤ N), F k) := by
  intro N
  induction N with
  | zero =>
      intro hconn _
      have h : (⋃ k, ⋃ (_ : k ≤ 0), F k) = F 0 := by
        ext y
        rw [mem_iUnion_le_nat]
        exact ⟨fun ⟨k, hk, hy⟩ => by rwa [Nat.le_zero.1 hk] at hy, fun hy => ⟨0, le_refl 0, hy⟩⟩
      rw [h]
      exact hconn 0 (le_refl 0)
  | succ N ih =>
      intro hconn hmeet
      have h : (⋃ k, ⋃ (_ : k ≤ N + 1), F k) = (⋃ k, ⋃ (_ : k ≤ N), F k) ∪ F (N + 1) := by
        ext y
        simp only [mem_iUnion_le_nat, Set.mem_union]
        constructor
        · rintro ⟨k, hk, hy⟩
          rcases Nat.lt_or_ge k (N + 1) with hlt | hge
          · exact Or.inl ⟨k, by omega, hy⟩
          · exact Or.inr (by rwa [show k = N + 1 by omega] at hy)
        · rintro (⟨k, hk, hy⟩ | hy)
          · exact ⟨k, by omega, hy⟩
          · exact ⟨N + 1, le_refl _, hy⟩
      rw [h]
      obtain ⟨z, hz1, hz2⟩ := hmeet N (by omega)
      exact IsConnected.union ⟨z, mem_iUnion_le_nat.2 ⟨N, le_refl N, hz1⟩, hz2⟩
        (ih (fun k hk => hconn k (by omega)) fun k hk => hmeet k (by omega))
        (hconn (N + 1) (le_refl _))

/-- One positive offset below an accuracy, below a geometric bound, and small enough against a
germ threshold. This is the arc's replacement for the `exists_common_bound` of
`Schoenflies/StripLocal.lean`, which is private there. -/
theorem exists_offset_bound {ε b X k : ℝ} (hε : 0 < ε) (hb : 0 < b) (hX : 0 < X) (hk : 0 < k) :
    ∃ σ : ℝ, 0 < σ ∧ σ < ε ∧ σ < b ∧ σ * k < X := by
  refine ⟨min (min (ε / 2) (b / 2)) (X / (2 * k)),
    lt_min (lt_min (by linarith) (by linarith)) (by positivity), ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  · exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
  · have h : min (min (ε / 2) (b / 2)) (X / (2 * k)) ≤ X / (2 * k) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h hk.le
    have h3 : X / (2 * k) * k = X / 2 := by field_simp
    rw [h3] at h2
    linarith

namespace ArcStrip

variable {n : ℕ} {A : PolyArc n} {D K : Set Plane} (S : ArcStrip A D K) {i j k : ℕ} {x : Plane}

/-! ### The overlaps

The blueprint's "consecutive edge and vertex blocks overlap in a nonempty labelled half-strip".
Both witnesses sit at across-coordinate `rho / 2`, at along-coordinate `3 lam / 2` from the
interior vertex in question. -/

theorem lam_lt_three_halves_lam : S.lam < 3 * S.lam / 2 := by have := S.lam_pos; linarith

theorem three_halves_lam_lt (hi : i ≤ n) : 3 * S.lam / 2 < A.len i - S.lam := by
  have := S.lam_pos
  have := S.four_lam_lt_len i hi
  linarith

theorem overlap_dist_lt : 3 * S.lam / 2 + S.rho / 2 < S.R := by
  have := S.rho_lt_lam
  have := S.two_lam_lt_R
  linarith

theorem mem_blockL_overlap_start (hi : i < n) :
    A.off (i + 1) (3 * S.lam / 2) (S.rho / 2) ∈ S.blockL (i + 1) :=
  S.mem_blockL_off.2 ⟨S.lam_lt_three_halves_lam, S.three_halves_lam_lt (by omega),
    by linarith [S.rho_pos], by linarith [S.rho_pos]⟩

theorem mem_blockR_overlap_start (hi : i < n) :
    A.off (i + 1) (3 * S.lam / 2) (-(S.rho / 2)) ∈ S.blockR (i + 1) :=
  S.mem_blockR_off.2 ⟨S.lam_lt_three_halves_lam, S.three_halves_lam_lt (by omega),
    by linarith [S.rho_pos], by linarith [S.rho_pos]⟩

theorem mem_blockL_overlap_finish (hi : i < n) :
    A.off i (A.len i - 3 * S.lam / 2) (S.rho / 2) ∈ S.blockL i := by
  have h1 : S.lam < A.len i - 3 * S.lam / 2 := by
    have := S.lam_pos; have := S.four_lam_lt_len i (by omega); linarith
  exact S.mem_blockL_off.2 ⟨h1, by have := S.lam_pos; linarith, by linarith [S.rho_pos],
    by linarith [S.rho_pos]⟩

theorem mem_blockR_overlap_finish (hi : i < n) :
    A.off i (A.len i - 3 * S.lam / 2) (-(S.rho / 2)) ∈ S.blockR i := by
  have h1 : S.lam < A.len i - 3 * S.lam / 2 := by
    have := S.lam_pos; have := S.four_lam_lt_len i (by omega); linarith
  exact S.mem_blockR_off.2 ⟨h1, by have := S.lam_pos; linarith, by linarith [S.rho_pos],
    by linarith [S.rho_pos]⟩

/-- **The overlap at the departure vertex.** -/
theorem mem_overlapL_start (hi : i < n) :
    A.off (i + 1) (3 * S.lam / 2) (S.rho / 2) ∈ S.blockL (i + 1) ∩ S.sectorL i := by
  refine ⟨S.mem_blockL_overlap_start hi,
    S.blockL_sub_mem_arcL_start hi (S.mem_blockL_overlap_start hi), ?_⟩
  refine lt_of_le_of_lt PolyArc.dist_off_vertex_le ?_
  rw [abs_of_pos (by linarith [S.lam_pos] : (0:ℝ) < 3 * S.lam / 2),
    abs_of_pos (by linarith [S.rho_pos] : (0:ℝ) < S.rho / 2)]
  exact S.overlap_dist_lt

/-- **The overlap at the arrival vertex.** -/
theorem mem_overlapL_finish (hi : i < n) :
    A.off i (A.len i - 3 * S.lam / 2) (S.rho / 2) ∈ S.blockL i ∩ S.sectorL i := by
  refine ⟨S.mem_blockL_overlap_finish hi,
    S.blockL_sub_mem_arcL_finish hi (S.mem_blockL_overlap_finish hi), ?_⟩
  refine lt_of_le_of_lt PolyArc.dist_off_vertex_succ_le ?_
  rw [show A.len i - 3 * S.lam / 2 - A.len i = -(3 * S.lam / 2) by ring,
    abs_neg, abs_of_pos (by linarith [S.lam_pos] : (0:ℝ) < 3 * S.lam / 2),
    abs_of_pos (by linarith [S.rho_pos] : (0:ℝ) < S.rho / 2)]
  exact S.overlap_dist_lt

theorem mem_overlapR_start (hi : i < n) :
    A.off (i + 1) (3 * S.lam / 2) (-(S.rho / 2)) ∈ S.blockR (i + 1) ∩ S.sectorR i := by
  refine ⟨S.mem_blockR_overlap_start hi,
    S.blockR_sub_mem_arcR_start hi (S.mem_blockR_overlap_start hi), ?_⟩
  refine lt_of_le_of_lt PolyArc.dist_off_vertex_le ?_
  rw [abs_of_pos (by linarith [S.lam_pos] : (0:ℝ) < 3 * S.lam / 2),
    abs_neg, abs_of_pos (by linarith [S.rho_pos] : (0:ℝ) < S.rho / 2)]
  exact S.overlap_dist_lt

theorem mem_overlapR_finish (hi : i < n) :
    A.off i (A.len i - 3 * S.lam / 2) (-(S.rho / 2)) ∈ S.blockR i ∩ S.sectorR i := by
  refine ⟨S.mem_blockR_overlap_finish hi,
    S.blockR_sub_mem_arcR_finish hi (S.mem_blockR_overlap_finish hi), ?_⟩
  refine lt_of_le_of_lt PolyArc.dist_off_vertex_succ_le ?_
  rw [show A.len i - 3 * S.lam / 2 - A.len i = -(3 * S.lam / 2) by ring,
    abs_neg, abs_of_pos (by linarith [S.lam_pos] : (0:ℝ) < 3 * S.lam / 2),
    abs_neg, abs_of_pos (by linarith [S.rho_pos] : (0:ℝ) < S.rho / 2)]
  exact S.overlap_dist_lt

theorem blockL_nonempty (hi : i ≤ n) : (S.blockL i).Nonempty :=
  ⟨A.off i (3 * S.lam / 2) (S.rho / 2), S.mem_blockL_off.2
    ⟨S.lam_lt_three_halves_lam, S.three_halves_lam_lt hi, by linarith [S.rho_pos],
      by linarith [S.rho_pos]⟩⟩

theorem blockR_nonempty (hi : i ≤ n) : (S.blockR i).Nonempty :=
  ⟨A.off i (3 * S.lam / 2) (-(S.rho / 2)), S.mem_blockR_off.2
    ⟨S.lam_lt_three_halves_lam, S.three_halves_lam_lt hi, by linarith [S.rho_pos],
      by linarith [S.rho_pos]⟩⟩

theorem isConnected_blockL (hi : i ≤ n) : IsConnected (S.blockL i) :=
  S.convex_blockL.isConnected (S.blockL_nonempty hi)

theorem isConnected_blockR (hi : i ≤ n) : IsConnected (S.blockR i) :=
  S.convex_blockR.isConnected (S.blockR_nonempty hi)

/-! ### The two tracks are connected -/

theorem isConnected_chainL (hk : k ≤ n) : IsConnected (S.chainL k) := by
  cases k with
  | zero => exact S.isConnected_blockL (Nat.zero_le n)
  | succ k =>
      exact IsConnected.union ⟨_, (S.mem_overlapL_start (by omega)).2,
        (S.mem_overlapL_start (by omega)).1⟩ (S.isConnected_sectorL (by omega))
        (S.isConnected_blockL hk)

theorem isConnected_chainR (hk : k ≤ n) : IsConnected (S.chainR k) := by
  cases k with
  | zero => exact S.isConnected_blockR (Nat.zero_le n)
  | succ k =>
      exact IsConnected.union ⟨_, (S.mem_overlapR_start (by omega)).2,
        (S.mem_overlapR_start (by omega)).1⟩ (S.isConnected_sectorR (by omega))
        (S.isConnected_blockR hk)

theorem chainL_meet (hk : k < n) : (S.chainL k ∩ S.chainL (k + 1)).Nonempty :=
  ⟨_, S.blockL_subset_chainL k (S.mem_overlapL_finish hk).1,
    Or.inl (S.mem_overlapL_finish hk).2⟩

theorem chainR_meet (hk : k < n) : (S.chainR k ∩ S.chainR (k + 1)).Nonempty :=
  ⟨_, S.blockR_subset_chainR k (S.mem_overlapR_finish hk).1,
    Or.inl (S.mem_overlapR_finish hk).2⟩

/-- **The left track of the collar is connected.** -/
theorem isConnected_sideL : IsConnected S.sideL :=
  isConnected_iUnion_chain n (fun _ hk => S.isConnected_chainL hk) fun _ hk => S.chainL_meet hk

/-- **The right track of the collar is connected.** -/
theorem isConnected_sideR : IsConnected S.sideR :=
  isConnected_iUnion_chain n (fun _ hk => S.isConnected_chainR hk) fun _ hk => S.chainR_meet hk

theorem isOpen_sideL : IsOpen S.sideL := by
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  rcases S.mem_sideL_iff.1 hy with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
  · exact ⟨S.blockL i, S.blockL_subset_sideL hi, S.isOpen_blockL, h⟩
  · exact ⟨S.sectorL i, S.sectorL_subset_sideL hi, S.isOpen_sectorL, h⟩

theorem isOpen_sideR : IsOpen S.sideR := by
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  rcases S.mem_sideR_iff.1 hy with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
  · exact ⟨S.blockR i, S.blockR_subset_sideR hi, S.isOpen_blockR, h⟩
  · exact ⟨S.sectorR i, S.sectorR_subset_sideR hi, S.isOpen_sectorR, h⟩

end ArcStrip

namespace ArcStrip

variable {n : ℕ} {A : PolyArc n} {D K : Set Plane} (S : ArcStrip A D K) {i j k : ℕ} {x : Plane}

/-! ### The two tracks are disjoint

Not a clause of `Schoenflies.ArcCollar` — the consumer does not need it — but it comes out of
the same four families times four families as in the cyclic case, and a later consumer will
want it. -/

theorem blockL_disjoint_blockR (hi : i ≤ n) (hj : j ≤ n) (hL : x ∈ S.blockL i)
    (hR : x ∈ S.blockR j) : False := by
  by_cases hij : j = i
  · rw [hij] at hR
    exact absurd (S.mem_blockL_iff.1 hL).2.2.1 (asymm (S.mem_blockR_iff.1 hR).2.2.2)
  · obtain ⟨c, hc, hd⟩ := S.exists_foot (S.blockL_subset_tube hL)
    obtain ⟨c', hc', hd'⟩ := S.exists_foot (S.blockR_subset_tube hR)
    have hsep := S.sep_trim_edge i hi j hj hij c hc _ (S.pt_mem_edge_of_trim hc')
    have h1 : dist (A.pt i c) (A.pt j c') ≤ dist (A.pt i c) x + dist x (A.pt j c') :=
      dist_triangle _ _ _
    rw [dist_comm] at hd
    linarith

theorem blockL_disjoint_sectorR (hi : i ≤ n) (hj : j < n) (hL : x ∈ S.blockL i)
    (hR : x ∈ S.sectorR j) : False := by
  by_cases hij : i = j
  · rw [hij] at hL
    exact (arcCCW_disjoint' (PolyArc.det_rays_ne_zero hj)).ne_of_mem
      hR.1 (S.blockL_sub_mem_arcL_finish hj hL) rfl
  by_cases hij2 : i = j + 1
  · rw [hij2] at hL
    exact (arcCCW_disjoint' (PolyArc.det_rays_ne_zero hj)).ne_of_mem
      hR.1 (S.blockL_sub_mem_arcL_start hj hL) rfl
  · exact S.tube_notMem_ball_vertex hi (by omega) (fun h => hij2 h.symm)
      (fun h => hij (by omega)) (S.blockL_subset_tube hL) hR.2

theorem sectorL_disjoint_blockR (hi : i < n) (hj : j ≤ n) (hL : x ∈ S.sectorL i)
    (hR : x ∈ S.blockR j) : False := by
  by_cases hij : j = i
  · rw [hij] at hR
    exact (arcCCW_disjoint' (PolyArc.det_rays_ne_zero hi)).ne_of_mem
      (S.blockR_sub_mem_arcR_finish hi hR) hL.1 rfl
  by_cases hij2 : j = i + 1
  · rw [hij2] at hR
    exact (arcCCW_disjoint' (PolyArc.det_rays_ne_zero hi)).ne_of_mem
      (S.blockR_sub_mem_arcR_start hi hR) hL.1 rfl
  · exact S.tube_notMem_ball_vertex hj (by omega) (fun h => hij2 h.symm)
      (fun h => hij (by omega)) (S.blockR_subset_tube hR) hL.2

theorem sectorL_disjoint_sectorR (hi : i < n) (hj : j < n) (hL : x ∈ S.sectorL i)
    (hR : x ∈ S.sectorR j) : False := by
  by_cases hij : i = j
  · rw [hij] at hL
    exact (arcCCW_disjoint' (PolyArc.det_rays_ne_zero hj)).ne_of_mem hR.1 hL.1 rfl
  · have hsep := S.sep_vertex (i + 1) (by omega) (j + 1) (by omega) (by omega)
    have hdL : dist x (A.vertex (i + 1)) < S.R := hL.2
    have hdR : dist x (A.vertex (j + 1)) < S.R := hR.2
    have h1 : dist (A.vertex (i + 1)) (A.vertex (j + 1)) ≤
        dist (A.vertex (i + 1)) x + dist x (A.vertex (j + 1)) := dist_triangle _ _ _
    rw [dist_comm (A.vertex (i + 1)) x] at h1
    linarith

/-- **The two tracks of the collar are disjoint.** -/
theorem sideL_disjoint_sideR : Disjoint S.sideL S.sideR := by
  rw [Set.disjoint_left]
  intro y hy hz
  rcases S.mem_sideL_iff.1 hy with ⟨i, hi, h⟩ | ⟨i, hi, h⟩ <;>
    rcases S.mem_sideR_iff.1 hz with ⟨j, hj, h'⟩ | ⟨j, hj, h'⟩
  · exact S.blockL_disjoint_blockR hi hj h h'
  · exact S.blockL_disjoint_sectorR hi hj h h'
  · exact S.sectorL_disjoint_blockR hi hj h h'
  · exact S.sectorL_disjoint_sectorR hi hj h h'

/-! ### The compact piece is inside the collar

`sep_ends` is what makes this work: a point of `K` on the first edge is at least `R` from the
first vertex, so it is never in the gap the collar leaves at that end, and symmetrically at the
other end. -/

/-- **`K` is inside the collar.** -/
theorem subset_nbhd : K ⊆ S.nbhd := by
  intro y hy
  obtain ⟨i, hi, hyi⟩ := PolyArc.mem_carrier_iff.1 (S.subset_carrier hy)
  obtain ⟨hend0, hend1⟩ := S.sep_ends y hy
  obtain ⟨c, ⟨hc0, hc1⟩, rfl⟩ := PolyArc.mem_edge_iff.1 hyi
  have hlow : i = 0 → S.R ≤ c := by
    intro h
    have heq : A.vertex 0 = A.vertex i := by rw [h]
    rwa [heq, PolyArc.dist_pt_vertex, abs_of_nonneg hc0] at hend0
  have hhigh : i = n → S.R ≤ A.len i - c := by
    intro h
    have heq : A.vertex (n + 1) = A.vertex (i + 1) := by rw [h]
    rw [heq, PolyArc.dist_pt_vertex_succ, abs_of_nonpos (by linarith)] at hend1
    linarith
  rcases lt_or_ge c S.R with h1 | h1
  · have hi0 : i ≠ 0 := fun h => by have h2 := hlow h; linarith
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    refine Or.inr (mem_iUnion_lt_nat.2 ⟨j, by omega, ?_⟩)
    rw [mem_ball, PolyArc.dist_pt_vertex, abs_of_nonneg hc0]
    exact h1
  rcases lt_or_ge (A.len i - S.R) c with h2 | h2
  · have hin : i ≠ n := fun h => by have h2' := hhigh h; linarith
    refine Or.inr (mem_iUnion_lt_nat.2 ⟨i, by omega, ?_⟩)
    rw [mem_ball, PolyArc.dist_pt_vertex_succ, abs_of_nonpos (by linarith)]
    linarith
  · refine Or.inl (mem_iUnion_le_nat.2 ⟨i, hi, ?_⟩)
    rw [PolyArc.pt]
    exact S.mem_tube_off.2 ⟨by linarith [S.lam_lt_R], by linarith [S.lam_lt_R],
      by linarith [S.rho_pos], S.rho_pos⟩

/-! ### Both tracks approach every point of `K` -/

/-- A sector comes arbitrarily close to its vertex: shrink a point of it towards the vertex,
which stays in the arc because an arc of directions is a cone. -/
theorem exists_near_sectorL (hi : i < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ S.sectorL i, dist y (A.vertex (i + 1)) < ε := by
  obtain ⟨z, hz⟩ := (S.isConnected_sectorL hi).nonempty
  have harc : z - A.vertex (i + 1) ∈ arcCCW (A.tang (i + 1)) (A.back i) := hz.1
  have hwne : z - A.vertex (i + 1) ≠ 0 := fun h => zero_notMem_arcCCW _ _ (h ▸ harc)
  have hwpos : 0 < ‖z - A.vertex (i + 1)‖ := norm_pos_iff.2 hwne
  have hzR : ‖z - A.vertex (i + 1)‖ < S.R := by rw [← dist_eq_norm]; exact hz.2
  refine ⟨A.vertex (i + 1) + (min 1 (ε / (2 * ‖z - A.vertex (i + 1)‖))) • (z - A.vertex (i + 1)),
    ⟨?_, ?_⟩, ?_⟩ <;>
    (have hδpos : 0 < min 1 (ε / (2 * ‖z - A.vertex (i + 1)‖)) := lt_min one_pos (by positivity)
     have hsub : A.vertex (i + 1) +
         (min 1 (ε / (2 * ‖z - A.vertex (i + 1)‖))) • (z - A.vertex (i + 1)) -
         A.vertex (i + 1) =
         (min 1 (ε / (2 * ‖z - A.vertex (i + 1)‖))) • (z - A.vertex (i + 1)) := by module)
  · rw [Set.mem_ofPred_eq, hsub]
    exact (smul_mem_arcCCW hδpos).2 harc
  · rw [mem_ball, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]
    have h1 : min 1 (ε / (2 * ‖z - A.vertex (i + 1)‖)) ≤ 1 := min_le_left _ _
    nlinarith
  · rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]
    have h2 : min 1 (ε / (2 * ‖z - A.vertex (i + 1)‖)) ≤ ε / (2 * ‖z - A.vertex (i + 1)‖) :=
      min_le_right _ _
    have hkey : ε / (2 * ‖z - A.vertex (i + 1)‖) * ‖z - A.vertex (i + 1)‖ = ε / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right h2 hwpos.le]

theorem exists_near_sectorR (hi : i < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ S.sectorR i, dist y (A.vertex (i + 1)) < ε := by
  obtain ⟨z, hz⟩ := (S.isConnected_sectorR hi).nonempty
  have harc : z - A.vertex (i + 1) ∈ arcCCW (A.back i) (A.tang (i + 1)) := hz.1
  have hwne : z - A.vertex (i + 1) ≠ 0 := fun h => zero_notMem_arcCCW _ _ (h ▸ harc)
  have hwpos : 0 < ‖z - A.vertex (i + 1)‖ := norm_pos_iff.2 hwne
  have hzR : ‖z - A.vertex (i + 1)‖ < S.R := by rw [← dist_eq_norm]; exact hz.2
  refine ⟨A.vertex (i + 1) + (min 1 (ε / (2 * ‖z - A.vertex (i + 1)‖))) • (z - A.vertex (i + 1)),
    ⟨?_, ?_⟩, ?_⟩ <;>
    (have hδpos : 0 < min 1 (ε / (2 * ‖z - A.vertex (i + 1)‖)) := lt_min one_pos (by positivity)
     have hsub : A.vertex (i + 1) +
         (min 1 (ε / (2 * ‖z - A.vertex (i + 1)‖))) • (z - A.vertex (i + 1)) -
         A.vertex (i + 1) =
         (min 1 (ε / (2 * ‖z - A.vertex (i + 1)‖))) • (z - A.vertex (i + 1)) := by module)
  · rw [Set.mem_ofPred_eq, hsub]
    exact (smul_mem_arcCCW hδpos).2 harc
  · rw [mem_ball, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]
    have h1 : min 1 (ε / (2 * ‖z - A.vertex (i + 1)‖)) ≤ 1 := min_le_left _ _
    nlinarith
  · rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]
    have h2 : min 1 (ε / (2 * ‖z - A.vertex (i + 1)‖)) ≤ ε / (2 * ‖z - A.vertex (i + 1)‖) :=
      min_le_right _ _
    have hkey : ε / (2 * ‖z - A.vertex (i + 1)‖) * ‖z - A.vertex (i + 1)‖ = ε / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right h2 hwpos.le]

/-- **Both tracks come arbitrarily close to every point of `K`.** In the middle of an edge this
is the block; at an interior vertex it is `exists_near_sectorL`; in between it is the germ with
the progress held fixed and the offset shrunk below the corner's threshold. The two cases the
cyclic argument does not have — a point near an *extreme* vertex, where there is no sector —
are excluded by `sep_ends`. -/
theorem exists_near_sides (hx : x ∈ K) {ε : ℝ} (hε : 0 < ε) :
    (∃ y ∈ S.sideL, dist x y < ε) ∧ (∃ y ∈ S.sideR, dist x y < ε) := by
  obtain ⟨i, hi, hxi⟩ := PolyArc.mem_carrier_iff.1 (S.subset_carrier hx)
  obtain ⟨hend0, hend1⟩ := S.sep_ends x hx
  obtain ⟨c, ⟨hc0, hc1⟩, rfl⟩ := PolyArc.mem_edge_iff.1 hxi
  have hlow : i = 0 → S.R ≤ c := by
    intro h
    have heq : A.vertex 0 = A.vertex i := by rw [h]
    rwa [heq, PolyArc.dist_pt_vertex, abs_of_nonneg hc0] at hend0
  have hhigh : i = n → S.R ≤ A.len i - c := by
    intro h
    have heq : A.vertex (n + 1) = A.vertex (i + 1) := by rw [h]
    rw [heq, PolyArc.dist_pt_vertex_succ, abs_of_nonpos (by linarith)] at hend1
    linarith
  rcases eq_or_lt_of_le hc0 with hc0' | hc0'
  · -- the initial vertex of the edge, which `sep_ends` forces to be an interior vertex
    have hi0 : i ≠ 0 := fun h => by
      have h2 := hlow h; rw [← hc0'] at h2; linarith [S.R_pos]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hj : j < n := by omega
    rw [← hc0', PolyArc.pt_zero]
    obtain ⟨y, hy, hd⟩ := S.exists_near_sectorL hj hε
    obtain ⟨y', hy', hd'⟩ := S.exists_near_sectorR hj hε
    exact ⟨⟨y, S.sectorL_subset_sideL hj hy, by rw [dist_comm]; exact hd⟩,
      ⟨y', S.sectorR_subset_sideR hj hy', by rw [dist_comm]; exact hd'⟩⟩
  rcases eq_or_lt_of_le hc1 with hc1' | hc1'
  · -- the terminal vertex of the edge
    have hin : i ≠ n := fun h => by
      have h2 := hhigh h; rw [hc1'] at h2; linarith [S.R_pos]
    have hin' : i < n := by omega
    rw [hc1', PolyArc.pt_len]
    obtain ⟨y, hy, hd⟩ := S.exists_near_sectorL hin' hε
    obtain ⟨y', hy', hd'⟩ := S.exists_near_sectorR hin' hε
    exact ⟨⟨y, S.sectorL_subset_sideL hin' hy, by rw [dist_comm]; exact hd⟩,
      ⟨y', S.sectorR_subset_sideR hin' hy', by rw [dist_comm]; exact hd'⟩⟩
  by_cases hmid : S.lam < c ∧ c < A.len i - S.lam
  · -- an interior point of the middle stretch: the block does it
    have hσpos : 0 < min (S.rho / 2) (ε / 2) := lt_min (by linarith [S.rho_pos]) (by linarith)
    have hσrho : min (S.rho / 2) (ε / 2) < S.rho :=
      lt_of_le_of_lt (min_le_left _ _) (by linarith [S.rho_pos])
    have hσε : min (S.rho / 2) (ε / 2) < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    refine ⟨⟨A.off i c (min (S.rho / 2) (ε / 2)), S.blockL_subset_sideL hi
        (S.mem_blockL_off.2 ⟨hmid.1, hmid.2, hσpos, hσrho⟩), ?_⟩,
      ⟨A.off i c (-min (S.rho / 2) (ε / 2)), S.blockR_subset_sideR hi
        (S.mem_blockR_off.2 ⟨hmid.1, hmid.2, by linarith, by linarith⟩), ?_⟩⟩
    · rw [dist_comm, PolyArc.dist_off_pt, abs_of_pos hσpos]; exact hσε
    · rw [dist_comm, PolyArc.dist_off_pt,
        abs_of_neg (by linarith : -min (S.rho / 2) (ε / 2) < 0)]
      linarith
  push Not at hmid
  by_cases hnear : c ≤ S.lam
  · -- near the initial vertex, which `sep_ends` again forces to be interior
    have hi0 : i ≠ 0 := fun h => by have h2 := hlow h; linarith [S.lam_lt_R]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hj : j < n := by omega
    have hdet : 0 < |det (A.back j) (A.tang (j + 1))| := abs_pos.2 (PolyArc.det_rays_ne_zero hj)
    have hker : (0 : ℝ) < 1 + |inner ℝ (A.back j) (A.tang (j + 1))| := by positivity
    obtain ⟨σ, hσpos, hσε, hσR, hσm⟩ := exists_offset_bound hε
      (show (0 : ℝ) < S.R - S.lam by linarith [S.lam_lt_R]) (mul_pos hc0' hdet) hker
    have hgerm : σ * |inner ℝ (A.back j) (A.tang (j + 1))| <
        c * |det (A.back j) (A.tang (j + 1))| := by
      have h1 := mul_le_mul_of_nonneg_left
        (show |inner ℝ (A.back j) (A.tang (j + 1))| ≤
          1 + |inner ℝ (A.back j) (A.tang (j + 1))| by linarith) hσpos.le
      linarith
    have hdv : ∀ τ : ℝ, |τ| ≤ σ → dist (A.off (j + 1) c τ) (A.vertex (j + 1)) < S.R := by
      intro τ hτ
      have h := PolyArc.dist_off_vertex_le (A := A) (i := j + 1) (t := c) (s := τ)
      rw [abs_of_pos hc0'] at h
      linarith
    refine ⟨⟨A.off (j + 1) c σ, S.sectorL_subset_sideL hj
        ⟨PolyArc.off_sub_mem_arcL_start hj hσpos hgerm, hdv σ (by rw [abs_of_pos hσpos])⟩, ?_⟩,
      ⟨A.off (j + 1) c (-σ), S.sectorR_subset_sideR hj
        ⟨PolyArc.off_sub_mem_arcR_start hj (by linarith) (by rw [neg_neg]; exact hgerm),
          hdv (-σ) (by rw [abs_of_neg (by linarith : -σ < 0), neg_neg])⟩, ?_⟩⟩
    · rw [dist_comm, PolyArc.dist_off_pt, abs_of_pos hσpos]; exact hσε
    · rw [dist_comm, PolyArc.dist_off_pt, abs_of_neg (by linarith : -σ < 0)]; linarith
  · -- near the terminal vertex
    push Not at hnear
    have hfar : A.len i - c ≤ S.lam := by have h := hmid hnear; linarith
    have hin : i ≠ n := fun h => by have h2 := hhigh h; linarith [S.lam_lt_R]
    have hin' : i < n := by omega
    have hdet : 0 < |det (A.back i) (A.tang (i + 1))| :=
      abs_pos.2 (PolyArc.det_rays_ne_zero hin')
    have hker : (0 : ℝ) < 1 + |inner ℝ (A.back i) (A.tang (i + 1))| := by positivity
    obtain ⟨σ, hσpos, hσε, hσR, hσm⟩ := exists_offset_bound hε
      (show (0 : ℝ) < S.R - S.lam by linarith [S.lam_lt_R])
      (mul_pos (show (0 : ℝ) < A.len i - c by linarith) hdet) hker
    have hgerm : σ * |inner ℝ (A.back i) (A.tang (i + 1))| <
        (A.len i - c) * |det (A.back i) (A.tang (i + 1))| := by
      have h1 := mul_le_mul_of_nonneg_left
        (show |inner ℝ (A.back i) (A.tang (i + 1))| ≤
          1 + |inner ℝ (A.back i) (A.tang (i + 1))| by linarith) hσpos.le
      linarith
    have hdv : ∀ τ : ℝ, |τ| ≤ σ → dist (A.off i c τ) (A.vertex (i + 1)) < S.R := by
      intro τ hτ
      have h := PolyArc.dist_off_vertex_succ_le (A := A) (i := i) (t := c) (s := τ)
      rw [abs_sub_comm, abs_of_pos (show (0 : ℝ) < A.len i - c by linarith)] at h
      linarith
    refine ⟨⟨A.off i c σ, S.sectorL_subset_sideL hin'
        ⟨PolyArc.off_sub_mem_arcL_finish hin' hσpos hgerm, hdv σ (by rw [abs_of_pos hσpos])⟩, ?_⟩,
      ⟨A.off i c (-σ), S.sectorR_subset_sideR hin'
        ⟨PolyArc.off_sub_mem_arcR_finish hin' (by linarith) (by rw [neg_neg]; exact hgerm),
          hdv (-σ) (by rw [abs_of_neg (by linarith : -σ < 0), neg_neg])⟩, ?_⟩⟩
    · rw [dist_comm, PolyArc.dist_off_pt, abs_of_pos hσpos]; exact hσε
    · rw [dist_comm, PolyArc.dist_off_pt, abs_of_neg (by linarith : -σ < 0)]; linarith

/-- Every point of `K` is in the closure of the left track. -/
theorem subset_closure_sideL : K ⊆ closure S.sideL := by
  intro y hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨⟨z, hz, hd⟩, -⟩ := S.exists_near_sides hy hε
  exact ⟨z, hz, hd⟩

/-- Every point of `K` is in the closure of the right track. -/
theorem subset_closure_sideR : K ⊆ closure S.sideR := by
  intro y hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨-, ⟨z, hz, hd⟩⟩ := S.exists_near_sides hy hε
  exact ⟨z, hz, hd⟩

/-! ### Lemma 1.8 (b) -/

/-- **The two-sided collar of the compact piece `K` along the arc**, as the record
`Schoenflies.ArcCollar` that `Schoenflies/CrosscutAtMostTwo.lean` consumes. The construction is
exported, not existentially packaged: `nbhd`, `sideL` and `sideR` are definitions with an API
of their own, and `Schoenflies.ArcStrip.sideL_disjoint_sideR` and
`Schoenflies.ArcStrip.isOpen_sideL` are two clauses of Lemma 1.8 (b) that the record drops. -/
noncomputable def collar : ArcCollar D A.carrier K where
  nbhd := S.nbhd
  left := S.sideL
  right := S.sideR
  isOpen_nbhd := S.isOpen_nbhd
  subset_nbhd := S.subset_nbhd
  nbhd_subset := S.nbhd_subset
  nbhd_diff := S.nbhd_diff_carrier
  isConnected_left := S.isConnected_sideL
  isConnected_right := S.isConnected_sideR
  subset_closure_left := S.subset_closure_sideL
  subset_closure_right := S.subset_closure_sideR

@[simp] theorem collar_nbhd : S.collar.nbhd = S.nbhd := rfl
@[simp] theorem collar_left : S.collar.left = S.sideL := rfl
@[simp] theorem collar_right : S.collar.right = S.sideR := rfl

end ArcStrip

/-! ## Choosing the constants

The blueprint's own recipe, in the blueprint's order, with the two clauses about the prescribed
open set folded in at the step where they can be met.

1. `R` from the edge lengths, the pairwise vertex separations, the distance from each vertex to
   each nonincident edge, the openness of `D` at each interior vertex, and the distance from `K`
   to the two endpoints of the arc.
2. `lam := R / 5`, which gives `2 lam < R` and, through `R ≤ len i`, also `4 lam < len i`.
3. `rho` from the distance of each *trimmed* edge to every other edge, from the germ threshold
   at every interior vertex, and from the compact separation of each trimmed edge from the
   complement of `D`. Step 3 is where "the collar is inside `D`" is really paid for: a trimmed
   core is a compact subset of `D`, because the only points of the arc outside `D` are its two
   endpoints and the trim removes them. -/

namespace PolyArc

variable {n : ℕ} {A : PolyArc n} {i : ℕ} {c : ℝ}

/-- A point of a trimmed core is not the first vertex of the arc: on the first edge the trim
keeps it away, and on any other edge simplicity does. -/
theorem pt_ne_vertex_zero {lam : ℝ} (hlam : 0 < lam) (hi : i ≤ n)
    (hc : c ∈ Set.Icc lam (A.len i - lam)) : A.pt i c ≠ A.vertex 0 := by
  have hmem : A.pt i c ∈ A.edge i :=
    pt_mem_edge ⟨le_trans hlam.le hc.1, le_trans hc.2 (by linarith)⟩
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · intro h
    have hd : dist (A.pt 0 c) (A.vertex 0) = |c| := dist_pt_vertex
    rw [h, dist_self, abs_of_nonneg (le_trans hlam.le hc.1)] at hd
    linarith [hc.1]
  · intro h
    exact vertex_notMem_edge (A := A) (i := 0) (j := i) (by omega) hi (by omega) (by omega)
      (h ▸ hmem)

/-- …nor the last vertex of the arc. -/
theorem pt_ne_vertex_last {lam : ℝ} (hlam : 0 < lam) (hi : i ≤ n)
    (hc : c ∈ Set.Icc lam (A.len i - lam)) : A.pt i c ≠ A.vertex (n + 1) := by
  have hmem : A.pt i c ∈ A.edge i :=
    pt_mem_edge ⟨le_trans hlam.le hc.1, le_trans hc.2 (by linarith)⟩
  rcases Nat.lt_or_ge i n with hilt | hige
  · intro h
    exact vertex_notMem_edge (A := A) (i := n + 1) (j := i) (le_refl _) hi (by omega) (by omega)
      (h ▸ hmem)
  · have hin : i = n := by omega
    intro h
    have hd : dist (A.pt i c) (A.vertex (i + 1)) = |c - A.len i| := dist_pt_vertex_succ
    have heq : A.vertex (i + 1) = A.vertex (n + 1) := by rw [hin]
    rw [heq, h, dist_self, abs_of_nonpos (by linarith [hc.2, hlam] : c - A.len i ≤ 0)] at hd
    linarith [hc.2]

/-- **Step 1: the cone radius.** -/
theorem exists_cone_radius (A : PolyArc n) {D K : Set Plane} (hD : IsOpen D)
    (hKcompact : IsCompact K) (hKD : K ⊆ D) (hint : ∀ j, 1 ≤ j → j ≤ n → A.vertex j ∈ D)
    (ha : A.vertex 0 ∉ D) (hb : A.vertex (n + 1) ∉ D) :
    ∃ R > 0, (∀ i ≤ n, R ≤ A.len i) ∧
      (∀ i ≤ n + 1, ∀ j ≤ n + 1, i ≠ j → 2 * R ≤ dist (A.vertex i) (A.vertex j)) ∧
      (∀ i ≤ n + 1, ∀ j ≤ n, i ≠ j → i ≠ j + 1 → ∀ y ∈ A.edge j, 2 * R ≤ dist (A.vertex i) y) ∧
      (∀ i < n, ball (A.vertex (i + 1)) R ⊆ D) ∧
      (∀ x ∈ K, R ≤ dist x (A.vertex 0) ∧ R ≤ dist x (A.vertex (n + 1))) := by
  -- (1) below every edge length
  obtain ⟨e₁, he₁, hlen⟩ :=
    exists_pos_le_of_finite (Set.finite_le_nat n) (f := fun i => A.len i) fun _ _ => len_pos
  -- (2) the pairwise vertex separations
  have h₂ : ∃ ε > 0, ∀ p : ℕ × ℕ, p ∈ ({i | i ≤ n + 1} ×ˢ {i | i ≤ n + 1}) →
      (p.1 ≠ p.2 → ε ≤ dist (A.vertex p.1) (A.vertex p.2)) := by
    refine exists_pos_forall_of_finite
      ((Set.finite_le_nat (n + 1)).prod (Set.finite_le_nat (n + 1))) ?_ ?_
    · intro _ δ ε _ hδε h hne
      exact le_trans hδε (h hne)
    · rintro ⟨i, j⟩ -
      by_cases hij : i = j
      · exact ⟨1, one_pos, fun h => absurd hij h⟩
      · exact ⟨dist (A.vertex i) (A.vertex j), dist_pos.2 fun h => hij (A.vertex_inj h),
          fun _ => le_refl _⟩
  -- (3) a vertex against the edges it is not incident to
  have h₃ : ∃ ε > 0, ∀ p : ℕ × ℕ, p ∈ ({i | i ≤ n + 1} ×ˢ {i | i ≤ n}) →
      (p.1 ≠ p.2 → p.1 ≠ p.2 + 1 → ∀ y ∈ A.edge p.2, ε ≤ dist (A.vertex p.1) y) := by
    refine exists_pos_forall_of_finite
      ((Set.finite_le_nat (n + 1)).prod (Set.finite_le_nat n)) ?_ ?_
    · intro _ δ ε _ hδε h h1 h2 y hy
      exact le_trans hδε (h h1 h2 y hy)
    · rintro ⟨i, j⟩ hp
      by_cases h1 : i = j
      · exact ⟨1, one_pos, fun h => absurd h1 h⟩
      by_cases h2 : i = j + 1
      · exact ⟨1, one_pos, fun _ h => absurd h2 h⟩
      · obtain ⟨ρ, hρ, hsep⟩ := Plane.exists_dist_pos isCompact_singleton isCompact_edge
          (Set.disjoint_singleton_left.2 (vertex_notMem_edge hp.1 hp.2 h1 h2))
        exact ⟨ρ, hρ, fun _ _ y hy => hsep _ rfl y hy⟩
  -- (4) the prescribed open set, at the interior vertices
  have h₄ : ∃ ε > 0, ∀ i : ℕ, i ∈ {i | i < n} → ball (A.vertex (i + 1)) ε ⊆ D := by
    refine exists_pos_forall_of_finite (Set.finite_lt_nat n) ?_ ?_
    · intro _ δ ε _ hδε h
      exact subset_trans (ball_subset_ball hδε) h
    · intro i hi
      have hi' : i < n := hi
      exact Metric.isOpen_iff.1 hD _ (hint (i + 1) (by omega) (by omega))
  -- (5) the two endpoints of the arc, which are off `K`
  obtain ⟨e₅, he₅, hK0⟩ := Plane.exists_dist_pos hKcompact isCompact_singleton
    (Set.disjoint_singleton_right.2 fun h => ha (hKD h))
  obtain ⟨e₆, he₆, hK1⟩ := Plane.exists_dist_pos hKcompact isCompact_singleton
    (Set.disjoint_singleton_right.2 fun h => hb (hKD h))
  obtain ⟨e₂, he₂, hvv⟩ := h₂
  obtain ⟨e₃, he₃, hve⟩ := h₃
  obtain ⟨e₄, he₄, hball⟩ := h₄
  refine ⟨min (min e₁ (e₂ / 2)) (min (e₃ / 2) (min e₄ (min e₅ e₆))),
    lt_min (lt_min he₁ (by linarith)) (lt_min (by linarith) (lt_min he₄ (lt_min he₅ he₆))),
    fun i hi => ?_, fun i hi j hj hij => ?_, fun i hi j hj h1 h2 y hy => ?_,
    fun i hi => ?_, fun x hx => ⟨?_, ?_⟩⟩
  · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (hlen i hi)
  · have h := hvv (i, j) (Set.mk_mem_prod hi hj) hij
    have hm : min (min e₁ (e₂ / 2)) (min (e₃ / 2) (min e₄ (min e₅ e₆))) ≤ e₂ / 2 :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  · have h := hve (i, j) (Set.mk_mem_prod hi hj) h1 h2 y hy
    have hm : min (min e₁ (e₂ / 2)) (min (e₃ / 2) (min e₄ (min e₅ e₆))) ≤ e₃ / 2 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  · exact subset_trans (ball_subset_ball
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))) (hball i hi)
  · exact le_trans (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
      (hK0 x hx _ rfl)
  · exact le_trans (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
      (hK1 x hx _ rfl)

/-- **Step 3: the half-width.** -/
theorem exists_half_width (A : PolyArc n) {D : Set Plane} {lam : ℝ} (hD : IsOpen D)
    (hlam : 0 < lam) (hcore : ∀ i ≤ n, A.trimmed i lam ⊆ D) :
    ∃ rho > 0, rho < lam ∧
      (∀ i ≤ n, ∀ j ≤ n, j ≠ i → ∀ c ∈ Set.Icc lam (A.len i - lam), ∀ y ∈ A.edge j,
        2 * rho ≤ dist (A.pt i c) y) ∧
      (∀ i < n, rho * (1 + |inner ℝ (A.back i) (A.tang (i + 1))|) ≤
        lam * |det (A.back i) (A.tang (i + 1))|) ∧
      (∀ i ≤ n, ∀ c ∈ Set.Icc lam (A.len i - lam), ball (A.pt i c) rho ⊆ D) := by
  -- (1) each trimmed edge against every other edge
  have h₁ : ∃ ε > 0, ∀ p : ℕ × ℕ, p ∈ ({i | i ≤ n} ×ˢ {i | i ≤ n}) →
      (p.2 ≠ p.1 → ∀ x ∈ A.trimmed p.1 lam, ∀ y ∈ A.edge p.2, ε ≤ dist x y) := by
    refine exists_pos_forall_of_finite ((Set.finite_le_nat n).prod (Set.finite_le_nat n)) ?_ ?_
    · intro _ δ ε _ hδε h hne x hx y hy
      exact le_trans hδε (h hne x hx y hy)
    · rintro ⟨i, j⟩ hp
      by_cases hij : j = i
      · exact ⟨1, one_pos, fun h => absurd hij h⟩
      · obtain ⟨ρ, hρ, hsep⟩ := Plane.exists_dist_pos isCompact_trimmed isCompact_edge
          (trimmed_disjoint_edge hlam hp.1 hp.2 hij)
        exact ⟨ρ, hρ, fun _ => hsep⟩
  -- (2) the germ threshold at every interior vertex
  have h₂ : ∃ ε > 0, ∀ i : ℕ, i ∈ {i | i < n} →
      ε * (1 + |inner ℝ (A.back i) (A.tang (i + 1))|) ≤
        lam * |det (A.back i) (A.tang (i + 1))| := by
    refine exists_pos_forall_of_finite (Set.finite_lt_nat n) ?_ ?_
    · intro i δ ε _ hδε h
      have hnn : (0 : ℝ) ≤ 1 + |inner ℝ (A.back i) (A.tang (i + 1))| := by positivity
      nlinarith
    · intro i hi
      have hi' : i < n := hi
      have hbd : 0 < |det (A.back i) (A.tang (i + 1))| := abs_pos.2 (det_rays_ne_zero hi')
      have hac : (0 : ℝ) < 1 + |inner ℝ (A.back i) (A.tang (i + 1))| := by positivity
      exact ⟨lam * |det (A.back i) (A.tang (i + 1))| /
          (1 + |inner ℝ (A.back i) (A.tang (i + 1))|),
        div_pos (mul_pos hlam hbd) hac, le_of_eq (by field_simp)⟩
  -- (3) the prescribed open set, along every trimmed core
  have h₃ : ∃ ε > 0, ∀ i : ℕ, i ∈ {i | i ≤ n} →
      ∀ c ∈ Set.Icc lam (A.len i - lam), ball (A.pt i c) ε ⊆ D := by
    refine exists_pos_forall_of_finite (Set.finite_le_nat n) ?_ ?_
    · intro _ δ ε _ hδε h c hc
      exact subset_trans (ball_subset_ball hδε) (h c hc)
    · intro i hi
      have hi' : i ≤ n := hi
      obtain ⟨ρ, hρ, hsub⟩ :=
        Plane.exists_thickening_subset isCompact_trimmed hD (hcore i hi')
      exact ⟨ρ, hρ, fun c hc y hy => hsub (mem_thickening_iff.2 ⟨A.pt i c, pt_mem_trimmed hc, hy⟩)⟩
  obtain ⟨ε₁, hε₁, htrim⟩ := h₁
  obtain ⟨ε₂, hε₂, hgerm⟩ := h₂
  obtain ⟨ε₃, hε₃, hballs⟩ := h₃
  refine ⟨min (min (ε₁ / 2) ε₂) (min ε₃ (lam / 2)),
    lt_min (lt_min (by linarith) hε₂) (lt_min hε₃ (by linarith)), ?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith)
  · intro i hi j hj hij c hc y hy
    have h := htrim (i, j) (Set.mk_mem_prod hi hj) hij _ (pt_mem_trimmed hc) y hy
    have hm : min (min (ε₁ / 2) ε₂) (min ε₃ (lam / 2)) ≤ ε₁ / 2 :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  · intro i hi
    have h := hgerm i hi
    have hnn : (0 : ℝ) ≤ 1 + |inner ℝ (A.back i) (A.tang (i + 1))| := by positivity
    have hm : min (min (ε₁ / 2) ε₂) (min ε₃ (lam / 2)) ≤ ε₂ :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    nlinarith
  · intro i hi c hc
    exact subset_trans (ball_subset_ball
      (le_trans (min_le_right _ _) (min_le_left _ _))) (hballs i hi c hc)

end PolyArc

/-- **Lemma 1.8 (b), the constants.** A simple polygonal arc whose two endpoints lie outside the
region `D` and whose remaining points lie inside it carries an `ArcStrip` for every compact
piece `K` of `D ∩ P`. -/
theorem exists_arcStrip {n : ℕ} (A : PolyArc n) {D K : Set Plane} (hD : IsOpen D)
    (ha : A.vertex 0 ∉ D) (hb : A.vertex (n + 1) ∉ D)
    (hPD : A.carrier \ {A.vertex 0, A.vertex (n + 1)} ⊆ D)
    (hKcompact : IsCompact K) (hKsub : K ⊆ D ∩ A.carrier) :
    Nonempty (ArcStrip A D K) := by
  -- Every interior vertex is inside the region, being on the arc and distinct from its ends.
  have hint : ∀ j, 1 ≤ j → j ≤ n → A.vertex j ∈ D := by
    intro j h1 h2
    refine hPD ⟨PolyArc.vertex_mem_carrier h2, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h)
    · exact absurd (A.vertex_inj h) (by omega)
    · exact absurd (A.vertex_inj h) (by omega)
  obtain ⟨R, hR, hRlen, hRvv, hRve, hRball, hRends⟩ :=
    A.exists_cone_radius hD hKcompact (fun _ hz => (hKsub hz).1) hint ha hb
  have hlam : (0 : ℝ) < R / 5 := by linarith
  -- Every trimmed core is a compact subset of the region: the trim removes the two endpoints.
  have hcore : ∀ i ≤ n, A.trimmed i (R / 5) ⊆ D := by
    rintro i hi _ ⟨c, hc, rfl⟩
    refine hPD ⟨PolyArc.edge_subset_carrier hi (PolyArc.pt_mem_edge
      ⟨le_trans hlam.le hc.1, le_trans hc.2 (by linarith)⟩), ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h)
    · exact PolyArc.pt_ne_vertex_zero hlam hi hc h
    · exact PolyArc.pt_ne_vertex_last hlam hi hc h
  obtain ⟨rho, hrho, hrl, htrim, hgerm, hballs⟩ := A.exists_half_width hD hlam hcore
  exact ⟨⟨R, R / 5, rho, hrho, hrl, by linarith, fun i hi => by have := hRlen i hi; linarith,
    hRlen, hRvv, hRve, htrim, hgerm, hRball, hballs, fun _ hz => (hKsub hz).2, hRends⟩⟩

/-! ## Lemma 1.8 (b), and `HasArcCollars` -/

namespace PolyArc

/-- **Two-sided polygonal strips, the arc case.** Every compact piece of the arc lying inside
the region has a two-sided collar there. The collar is `ArcStrip.collar`, a construction, not an
existential: `Schoenflies.exists_arcStrip` produces the constants and every part of the collar is
a definition with an API. -/
theorem exists_arcCollar {n : ℕ} (A : PolyArc n) {D K : Set Plane} (hD : IsOpen D)
    (ha : A.vertex 0 ∉ D) (hb : A.vertex (n + 1) ∉ D)
    (hPD : A.carrier \ {A.vertex 0, A.vertex (n + 1)} ⊆ D)
    (hKcompact : IsCompact K) (hKsub : K ⊆ D ∩ A.carrier) :
    Nonempty (ArcCollar D A.carrier K) := by
  obtain ⟨S⟩ := exists_arcStrip A hD ha hb hPD hKcompact hKsub
  exact ⟨S.collar⟩

/-- **`HasArcCollars` for a polygonal arc.** This is the hypothesis of
`Schoenflies.crosscut_at_most_two`, discharged.

Note that neither connectedness nor nontriviality of `K` is used: the collar exists for *every*
compact subset of `D ∩ P`. -/
theorem hasArcCollars {n : ℕ} (A : PolyArc n) {D : Set Plane} (hD : IsOpen D)
    (ha : A.vertex 0 ∉ D) (hb : A.vertex (n + 1) ∉ D)
    (hPD : A.carrier \ {A.vertex 0, A.vertex (n + 1)} ⊆ D) :
    HasArcCollars D A.carrier :=
  fun _ hKsub hKcompact _ _ => A.exists_arcCollar hD ha hb hPD hKcompact hKsub

end PolyArc

/-- **`P` is a simple polygonal arc from `a` to `b`, presented by a vertex list.** This is the
arc analogue of what `Schoenflies.exists_closedPolygon` proves for a Jordan curve, and it is the
one thing this module does not prove; see the note at the end of the file. -/
def IsPolyArcCarrier (P : Set Plane) (a b : Plane) : Prop :=
  ∃ (n : ℕ) (A : PolyArc n), A.carrier = P ∧ A.vertex 0 = a ∧ A.vertex (n + 1) = b

/-- **`HasArcCollars` for a set presented as the carrier of a `PolyArc`.** The conclusion is
literally the `Schoenflies.HasArcCollars` that `Schoenflies/CrosscutAtMostTwo.lean` carries as a
hypothesis, and the hypotheses are those of `Schoenflies.crosscut_at_most_two` together with the
presentation of `P` by a vertex list. -/
theorem hasArcCollars {D P : Set Plane} {a b : Plane} (hD : IsOpen D)
    (ha : a ∉ D) (hb : b ∉ D) (hPD : P \ {a, b} ⊆ D) (hchain : IsPolyArcCarrier P a b) :
    HasArcCollars D P := by
  obtain ⟨n, A, rfl, rfl, rfl⟩ := hchain
  exact A.hasArcCollars hD ha hb hPD

/-- **Lemma "At most two sides" for a polygonal arc presented by a vertex list.** -/
theorem crosscut_at_most_two_of_polyArc {D P : Set Plane} {a b : Plane}
    (hDopen : IsOpen D) (hDconn : IsPreconnected D)
    (hP : IsArcBetween P a b) (hPpoly : IsPolygonal P)
    (ha : a ∉ D) (hb : b ∉ D) (hPD : P \ {a, b} ⊆ D) (hchain : IsPolyArcCarrier P a b) :
    ∃ zL ∈ D \ P, ∃ zR ∈ D \ P, ∀ x ∈ D \ P,
      x ∈ connectedComponentIn (D \ P) zL ∨ x ∈ connectedComponentIn (D \ P) zR :=
  crosscut_at_most_two hDopen hDconn hP hPpoly ha hb hPD
    (hasArcCollars hDopen ha hb hPD hchain)

/-- **Lemma "At most two sides", in the form the crosscut theorem consumes**, for a polygonal
arc presented by a vertex list. -/
theorem crosscut_components_exhaust_of_polyArc {D P : Set Plane} {a b v₁ v₂ : Plane}
    (hDopen : IsOpen D) (hDconn : IsPreconnected D)
    (hP : IsArcBetween P a b) (hPpoly : IsPolygonal P)
    (ha : a ∉ D) (hb : b ∉ D) (hPD : P \ {a, b} ⊆ D) (hchain : IsPolyArcCarrier P a b)
    (h₁ : v₁ ∈ D \ P) (h₂ : v₂ ∈ D \ P)
    (hne : connectedComponentIn (D \ P) v₁ ≠ connectedComponentIn (D \ P) v₂) :
    ∀ x ∈ D \ P, x ∈ connectedComponentIn (D \ P) v₁ ∨ x ∈ connectedComponentIn (D \ P) v₂ :=
  crosscut_components_exhaust hDopen hDconn hP hPpoly ha hb hPD
    (hasArcCollars hDopen ha hb hPD hchain) h₁ h₂ hne

/-! ## The presentation is faithful: the carrier is a simple polygonal arc

`PolyArc` is a *presentation*, so the interface owes a check in the other direction: that the
carrier of a `PolyArc` really is a simple polygonal arc between its two extreme vertices. Both
halves are an induction along the chain of edges, and the only input is simplicity: consecutive
edges meet exactly at the vertex they share, and nonconsecutive ones not at all.

With them, Lemma "At most two sides" for an arc presented by a vertex list has **no hypothesis
left standing** — `Schoenflies.polyArc_crosscut_at_most_two`. -/

namespace PolyArc

variable {n k : ℕ} {A : PolyArc n}

/-- The union of the first `k + 1` edges. -/
def prefixCarrier (A : PolyArc n) (k : ℕ) : Set Plane := ⋃ i, ⋃ (_ : i ≤ k), A.edge i

theorem mem_prefixCarrier_iff {x : Plane} :
    x ∈ A.prefixCarrier k ↔ ∃ i ≤ k, x ∈ A.edge i := mem_iUnion_le_nat

theorem prefixCarrier_zero : A.prefixCarrier 0 = A.edge 0 := by
  ext y
  rw [mem_prefixCarrier_iff]
  exact ⟨fun ⟨i, hi, hy⟩ => by rwa [Nat.le_zero.1 hi] at hy, fun hy => ⟨0, le_refl 0, hy⟩⟩

theorem prefixCarrier_succ :
    A.prefixCarrier (k + 1) = A.prefixCarrier k ∪ A.edge (k + 1) := by
  ext y
  simp only [mem_prefixCarrier_iff, Set.mem_union]
  constructor
  · rintro ⟨i, hi, hy⟩
    rcases Nat.lt_or_ge i (k + 1) with hlt | hge
    · exact Or.inl ⟨i, by omega, hy⟩
    · exact Or.inr (by rwa [show i = k + 1 by omega] at hy)
  · rintro (⟨i, hi, hy⟩ | hy)
    · exact ⟨i, by omega, hy⟩
    · exact ⟨k + 1, le_refl _, hy⟩

theorem prefixCarrier_last (A : PolyArc n) : A.prefixCarrier n = A.carrier := rfl

/-- **Consecutive edges meet exactly at the vertex they share**, and nonconsecutive ones not at
all: the union of the first `k + 1` edges meets edge `k + 1` only at `vertex (k + 1)`. -/
theorem prefixCarrier_meet (hk : k + 1 ≤ n) :
    ∀ z ∈ A.prefixCarrier k, z ∈ A.edge (k + 1) → z = A.vertex (k + 1) := by
  intro z hz hz'
  obtain ⟨i, hi, hzi⟩ := mem_prefixCarrier_iff.1 hz
  have h1 := A.edges_meet i (by omega) (k + 1) hk (by omega) ⟨hzi, hz'⟩
  have h2 := A.edges_meet (k + 1) hk i (by omega) (by omega) ⟨hz', hzi⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (A.vertex_inj (h1.symm.trans h2)) (by omega)
  · exact absurd (A.vertex_inj (h1.symm.trans h2)) (by omega)
  · exact h2
  · exact absurd (A.vertex_inj (h1.symm.trans h2)) (by omega)

/-- **The union of the first `k + 1` edges is an arc from the first vertex to `vertex (k + 1)`.**
-/
theorem isArcBetween_prefixCarrier (A : PolyArc n) :
    ∀ k ≤ n, IsArcBetween (A.prefixCarrier k) (A.vertex 0) (A.vertex (k + 1)) := by
  intro k
  induction k with
  | zero =>
      intro _
      rw [prefixCarrier_zero]
      exact isArcBetween_segment (vertex_ne (A := A) (i := 0))
  | succ k ih =>
      intro hk
      rw [prefixCarrier_succ]
      exact IsArcBetween.concatenate (ih (by omega))
        (isArcBetween_segment (vertex_ne (A := A) (i := k + 1))) (prefixCarrier_meet hk)

/-- **The carrier of a `PolyArc` is an arc between its two extreme vertices.** -/
theorem isArcBetween_carrier (A : PolyArc n) :
    IsArcBetween A.carrier (A.vertex 0) (A.vertex (n + 1)) :=
  A.isArcBetween_prefixCarrier n (le_refl n)

theorem isPolygonal_prefixCarrier (A : PolyArc n) : ∀ k, IsPolygonal (A.prefixCarrier k) := by
  intro k
  induction k with
  | zero => rw [prefixCarrier_zero]; exact isPolygonal_segment _ _
  | succ k ih =>
      rw [prefixCarrier_succ]
      exact ih.union (isPolygonal_segment _ _)
        ⟨A.vertex (k + 1), mem_prefixCarrier_iff.2 ⟨k, le_refl k, vertex_succ_mem_edge⟩,
          vertex_mem_edge⟩

/-- **The carrier of a `PolyArc` is polygonal.** -/
theorem isPolygonal_carrier (A : PolyArc n) : IsPolygonal A.carrier :=
  A.isPolygonal_prefixCarrier n

end PolyArc

/-- **Lemma "At most two sides" for a polygonal arc presented by a vertex list, with nothing
left standing.** The arc hypothesis and the polygonality hypothesis of
`Schoenflies.crosscut_at_most_two` are supplied by the presentation itself, and the collar
hypothesis by `Schoenflies.PolyArc.hasArcCollars`. -/
theorem polyArc_crosscut_at_most_two {n : ℕ} (A : PolyArc n) {D : Set Plane} (hDopen : IsOpen D)
    (hDconn : IsPreconnected D) (ha : A.vertex 0 ∉ D) (hb : A.vertex (n + 1) ∉ D)
    (hPD : A.carrier \ {A.vertex 0, A.vertex (n + 1)} ⊆ D) :
    ∃ zL ∈ D \ A.carrier, ∃ zR ∈ D \ A.carrier, ∀ x ∈ D \ A.carrier,
      x ∈ connectedComponentIn (D \ A.carrier) zL ∨
        x ∈ connectedComponentIn (D \ A.carrier) zR :=
  crosscut_at_most_two hDopen hDconn A.isArcBetween_carrier A.isPolygonal_carrier ha hb hPD
    (A.hasArcCollars hDopen ha hb hPD)

/-- **Lemma "At most two sides", in the form the crosscut theorem consumes**, for a polygonal
arc presented by a vertex list, with nothing left standing. -/
theorem polyArc_crosscut_components_exhaust {n : ℕ} (A : PolyArc n) {D : Set Plane}
    {v₁ v₂ : Plane} (hDopen : IsOpen D) (hDconn : IsPreconnected D) (ha : A.vertex 0 ∉ D)
    (hb : A.vertex (n + 1) ∉ D) (hPD : A.carrier \ {A.vertex 0, A.vertex (n + 1)} ⊆ D)
    (h₁ : v₁ ∈ D \ A.carrier) (h₂ : v₂ ∈ D \ A.carrier)
    (hne : connectedComponentIn (D \ A.carrier) v₁ ≠ connectedComponentIn (D \ A.carrier) v₂) :
    ∀ x ∈ D \ A.carrier, x ∈ connectedComponentIn (D \ A.carrier) v₁ ∨
      x ∈ connectedComponentIn (D \ A.carrier) v₂ :=
  crosscut_components_exhaust hDopen hDconn A.isArcBetween_carrier A.isPolygonal_carrier ha hb
    hPD (A.hasArcCollars hDopen ha hb hPD) h₁ h₂ hne

/-! ## The presentation is not vacuous: a straight crosscut

A nondegenerate segment is a `PolyArc 0`: one edge, no interior vertex, so both `edges_meet` and
`corner` are vacuous. The vertex function is padded past the segment by walking on in the same
direction, which keeps it injective — this is the padding convention the structure's docstring
describes, in its simplest instance. With it, `Schoenflies.hasArcCollars_segment` of
`Schoenflies/CrosscutAtMostTwo.lean` is a special case of `Schoenflies.hasArcCollars`, which
certifies that `Schoenflies.IsPolyArcCarrier` is satisfiable and that the whole apparatus above
is not vacuous. -/

/-- The one-edge arc from `a` to `b`, with its vertex list padded injectively past `b`. -/
noncomputable def segmentPolyArc {a b : Plane} (hab : a ≠ b) : PolyArc 0 where
  vertex := fun k => a + (k : ℝ) • (b - a)
  vertex_inj := by
    intro k l h
    have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    have key : ((k : ℝ) - (l : ℝ)) • (b - a) = 0 := by
      linear_combination (norm := module) h
    rcases smul_eq_zero.1 key with hk | hk
    · have hkl : (k : ℝ) = (l : ℝ) := by linarith
      exact_mod_cast hkl
    · exact absurd hk hba
  edges_meet := by
    intro i hi j hj hij
    exact absurd (show i = j by omega) hij
  corner := by
    intro i hi
    exact absurd hi (Nat.not_lt_zero i)

@[simp] theorem segmentPolyArc_vertex_zero {a b : Plane} (hab : a ≠ b) :
    (segmentPolyArc hab).vertex 0 = a := by
  change a + ((0 : ℕ) : ℝ) • (b - a) = a
  push_cast
  module

@[simp] theorem segmentPolyArc_vertex_one {a b : Plane} (hab : a ≠ b) :
    (segmentPolyArc hab).vertex 1 = b := by
  change a + ((1 : ℕ) : ℝ) • (b - a) = b
  push_cast
  module

theorem segmentPolyArc_carrier {a b : Plane} (hab : a ≠ b) :
    (segmentPolyArc hab).carrier = segment ℝ a b := by
  ext y
  rw [PolyArc.mem_carrier_iff]
  constructor
  · rintro ⟨i, hi, hy⟩
    have hi0 : i = 0 := by omega
    rw [hi0] at hy
    simpa only [PolyArc.edge, Nat.zero_add, segmentPolyArc_vertex_zero,
      segmentPolyArc_vertex_one] using hy
  · intro hy
    exact ⟨0, le_refl 0, by
      simpa only [PolyArc.edge, Nat.zero_add, segmentPolyArc_vertex_zero,
      segmentPolyArc_vertex_one] using hy⟩

/-- A nondegenerate segment is presented by a vertex list. -/
theorem isPolyArcCarrier_segment {a b : Plane} (hab : a ≠ b) :
    IsPolyArcCarrier (segment ℝ a b) a b :=
  ⟨0, segmentPolyArc hab, segmentPolyArc_carrier hab, segmentPolyArc_vertex_zero hab,
    segmentPolyArc_vertex_one hab⟩

/-!
## What is still missing

Exactly one thing: `Schoenflies.IsPolyArcCarrier`. Everything above is proved for an arc
*presented by its vertex list*, and `Schoenflies.hasArcCollars` therefore carries that
presentation as a hypothesis in place of the blueprint's set-level "`P` is a simple polygonal
arc" (`IsArcBetween P a b` together with `IsPolygonal P`).

The missing theorem is

```
theorem isPolyArcCarrier_of_isPolygonal {P : Set Plane} {a b : Plane}
    (hP : IsArcBetween P a b) (hpoly : IsPolygonal P) (hab : a ≠ b) : IsPolyArcCarrier P a b
```

the arc analogue of `Schoenflies.exists_closedPolygon`, which `Schoenflies/Realization.lean`
proves for a Jordan curve. It is a *normalisation* statement, not geometry: it says a set that
happens to be both an arc and a finite union of segments can be cut into a chain. The route is
the one `Schoenflies/Realization.lean` takes in the closed case, and its three steps are:

1. `Schoenflies.IsArcBetween.exists_poly_eq` already gives a vertex list `vs` with
   `poly vs = P`, `vs.head = a`, `vs.getLast = b`. That list may backtrack: nothing yet says its
   vertices occur in order along `P`.
2. Order them. Each segment `[vs i, vs (i+1)]` is contained in `P` and is an arc between its
   ends, so by `Schoenflies.IsArcBetween.eq_of_subset` it *is* the subarc of `P` between the two
   parameters. The parameters of the `vs i`, sorted and deduplicated, therefore cut `[0, 1]` into
   intervals each of which is covered by one of those segments, and the subarc over each is a
   segment. That is the chain, with `vertex_inj` and `edges_meet` immediate from injectivity of
   the parametrisation.
3. Delete redundant vertices, i.e. merge two consecutive collinear edges into one. This is the
   blueprint's own first sentence ("Delete redundant vertices at which two consecutive edges are
   collinear") and is what `corner` needs; the closed-curve analogue is
   `Schoenflies.PrePolygon.exists_closedPolygon_of_prePolygon`.

None of the three is formalised for an arc. The remaining results require no such interface.
-/

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/ArcCollars.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/PolyArcRealize.lean ======
section


/-!
# Realizing a simple polygonal arc as a `PolyArc`

`Schoenflies/ArcCollars.lean` proves blueprint Lemma 1.8 (b) — the two-sided collar of an arc,
hence `Schoenflies.HasArcCollars` — for an arc *presented by its vertex list*, a
`Schoenflies.PolyArc`, and carries the presentation itself as the hypothesis
`Schoenflies.IsPolyArcCarrier`. Nothing on `main` could supply that hypothesis for anything but
a straight segment, so `lem:crosscut-at-most-two` and `thm:general-crosscut` were not in fact
unblocked. This module closes the gap: a set that is both an arc between two points and
polygonal *is* the carrier of a `PolyArc`.

This is the arc analogue of `Schoenflies.exists_closedPolygon`, and the route is the one
`Schoenflies/Realization.lean` takes in the closed case, on a linear index instead of a cyclic
one. The closed-case machinery is reused verbatim wherever it does not mention the loop.

## The three steps

1. **Cut the point set into pieces.** `Schoenflies.exists_isClean` gives a finite list `Q` of
   nondegenerate segments occupying `P`, with pairwise disjoint interiors and no end interior to
   any of them; the two endpoints `a`, `b` of the arc are put on the cut list, so both are ends
   of pieces.
2. **Order the pieces along the arc.** The parametrisation `f` reaches an end of a piece at
   finitely many parameters; listed in increasing order they cut `[0, 1]` into gaps. A gap image
   is connected and misses the ends, so it lies in one piece interior; the interior is connected
   and covered by the closed gap images, so it lies in that one gap. Gaps and pieces correspond
   one to one and the ends, in the order `f` reaches them, are a *linear* vertex list.

   The only change from the closed case is bookkeeping at the far end. There the loop returns to
   `f 0`, so the parameters live in `[0, 1)` and the last gap wraps; here `f 1 = b` is a genuine
   extra vertex. Taking the parameter set to be `{t ∈ [0, 1) | f t` is an end of a piece`}` —
   *exactly* the set `Schoenflies/Realization.lean` uses — makes `Schoenflies.parNext` of the
   last index equal `1` by definition, which is precisely the missing right end. So
   `Schoenflies.par`, `Schoenflies.parNext` and `Schoenflies.exists_mem_gap` are used unchanged,
   and `n` parameters give `n` edges and `n + 1` vertices.
3. **Delete redundant vertices.** `Schoenflies.PreArc` is a `PolyArc` less its `corner` field,
   and `Schoenflies.PreArc.deleteVertex` removes one vertex at which the two edges are
   collinear. Each deletion shortens the list by one, so the induction terminates; unlike the
   cyclic case it can never get stuck, because a one-edge arc satisfies `corner` vacuously.

## Why the arc is not closed into a curve first

The tempting shortcut is to join `b` back to `a` by one extra polygonal path far from the arc,
apply `Schoenflies.exists_closedPolygon_arcs` to the resulting Jordan curve, and read the arc off
the cyclic list. It is circular. The return path has to meet `P` only at `a` and `b`, so it has
to leave `a` in a direction along which the arc does not run; knowing that there *is* such a
direction — that `P` is locally one segment at `a` — is a consequence of the realization, not an
input to it. A *straight* segment from `b` to `a` will not do either: an arc can perfectly well
cross the chord joining its endpoints. And avoiding `P` in the large needs `ℝ² ∖ P` connected,
which is `thm:arc-complement`, stated there with an explicit hypothesis. Route (A) below needs
none of this.

## Padding the vertex list

`PolyArc.vertex` is a function on all of `ℕ` asked to be *globally* injective — the convention
its docstring records, which supplies `A.tang i` and `A.len i` directly. A realization
produces `n + 1` vertices and nothing beyond, so the list has to be padded.
`Schoenflies.exists_injective_extend` does it once and for all, by walking off along the first
coordinate past every value the finite list takes.

## Blueprint

There is no blueprint label for this statement: like the closed-curve realization theorem of
`Schoenflies/Realization.lean` it is the bridge the blueprint takes for granted when it says
"let `P` be a simple polygonal arc with vertices `v_0, …, v_{n+1}`". Its consumers are
`lem:polygonal-collar` (b) and, through it, `lem:crosscut-at-most-two` and
`thm:general-crosscut`.

* `Schoenflies.exists_injective_extend` — a finite injective vertex list extends to an injective
  sequence.
* `Schoenflies.PreArc` — a `PolyArc` less the `corner` field: a simple polygonal arc presented by
  a vertex list, redundant vertices allowed. The arc analogue of `Schoenflies.PrePolygon`.
* `Schoenflies.skipIdx`, `Schoenflies.PreArc.deleteVertex`,
  `Schoenflies.PreArc.carrier_deleteVertex` — the blueprint's "delete redundant vertices at which
  two consecutive edges are collinear", as an operation. The arc analogue of
  `Schoenflies.PrePolygon.deleteLast`, and simpler: with a linear index no rotation is needed, so
  the vertex to be deleted stays where it is.
* `Schoenflies.PreArc.exists_polyArc` — the deletion run to completion. The arc analogue of
  `Schoenflies.PrePolygon.exists_closedPolygon_of_prePolygon`.
* `Schoenflies.exists_preArc_of_isArcBetween` — steps 1 and 2: a set-level simple polygonal arc
  is the carrier of a vertex list. The arc analogue of
  `Schoenflies.exists_prePolygon_of_isJordanCurve`.
* `Schoenflies.isPolyArcCarrier_of_isPolygonal` — **the realization theorem for arcs**, and the
  discharge of `Schoenflies.IsPolyArcCarrier`.
* `Schoenflies.hasArcCollars_of_isPolygonal` — blueprint Lemma 1.8 (b) for a set-level simple
  polygonal arc, with nothing left standing.
* `Schoenflies.IsCrosscut.hasArcCollars`, `Schoenflies.crosscut_at_most_two_of_isPolygonal` — the
  same at the call site of `thm:general-crosscut`.
-/

open Metric Set unitInterval

namespace Schoenflies

open Plane

/-! ## Padding a finite vertex list to an injective sequence

`PolyArc` asks for a globally injective `vertex : ℕ → Plane`; a realization only produces
`n + 2` points. The padding walks off along the first coordinate, past every value the finite
part takes, which keeps the extension injective and disjoint from the finite part. -/

/-- **A vertex list injective on an initial segment extends to an injective sequence.** This is
the padding convention `Schoenflies.PolyArc`'s docstring describes, supplied once. -/
theorem exists_injective_extend {N : ℕ} (v : ℕ → Plane)
    (hv : ∀ i < N, ∀ j < N, v i = v j → i = j) :
    ∃ w : ℕ → Plane, Function.Injective w ∧ ∀ k < N, w k = v k := by
  classical
  -- A bound on the first coordinates of the finite part.
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ k < N, v k 0 ≤ M := by
    obtain ⟨M, hM⟩ := ((Set.finite_lt_nat N).image fun k => v k 0).bddAbove
    exact ⟨M, fun k hk => hM ⟨k, hk, rfl⟩⟩
  refine ⟨fun k => if k < N then v k else Plane.mk (M + 1 + k) 0, ?_, fun k hk => by simp [hk]⟩
  intro k l hkl
  dsimp only at hkl
  by_cases hk : k < N <;> by_cases hl : l < N
  · rw [ite_eq_left hk, ite_eq_left hl] at hkl
    exact hv k hk l hl hkl
  · -- A listed point cannot equal a padded one: its first coordinate is too small.
    exfalso
    rw [ite_eq_left hk, ite_eq_right hl] at hkl
    have h1 : v k 0 = M + 1 + (l : ℝ) := by rw [hkl]; exact Plane.mk_zero _ _
    have h2 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    have h3 := hM k hk
    linarith
  · exfalso
    rw [ite_eq_right hk, ite_eq_left hl] at hkl
    have h1 : v l 0 = M + 1 + (k : ℝ) := by rw [← hkl]; exact Plane.mk_zero _ _
    have h2 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h3 := hM l hl
    linarith
  · rw [ite_eq_right hk, ite_eq_right hl] at hkl
    have h1 : M + 1 + (k : ℝ) = M + 1 + (l : ℝ) := by
      rw [← Plane.mk_zero (M + 1 + (k : ℝ)) 0, hkl]; exact Plane.mk_zero _ _
    exact_mod_cast (by linarith : (k : ℝ) = (l : ℝ))

/-! ## The index map of a deletion

On a linear index there is nothing to rotate: a vertex is deleted where it stands, and `skipIdx i`
is the inclusion of the shortened index set into the old one — the identity up to `i`, a shift by
one beyond it. It is the arc analogue of `Schoenflies.PrePolygon.emb`, and much simpler, because
that one has to wrap. -/

section SkipIdx

variable {i k : ℕ}

/-- The index map that skips over vertex `i + 1`. -/
def skipIdx (i k : ℕ) : ℕ := if k ≤ i then k else k + 1

theorem skipIdx_of_le (h : k ≤ i) : skipIdx i k = k := ite_eq_left h

theorem skipIdx_of_lt (h : i < k) : skipIdx i k = k + 1 := ite_eq_right (by omega)

theorem skipIdx_injective (i : ℕ) : Function.Injective (skipIdx i) := by
  intro k l h
  simp only [skipIdx] at h
  split_ifs at h <;> omega

theorem skipIdx_succ (h : k ≠ i) : skipIdx i (k + 1) = skipIdx i k + 1 := by
  simp only [skipIdx]
  split_ifs <;> omega

theorem skipIdx_ne_left (h : k ≠ i) : skipIdx i k ≠ i := by
  simp only [skipIdx]; split_ifs <;> omega

theorem skipIdx_ne_right (i k : ℕ) : skipIdx i k ≠ i + 1 := by
  simp only [skipIdx]; split_ifs <;> omega

end SkipIdx

/-! ## Arcs before normalization

`PreArc` is `PolyArc` with the `corner` field removed, exactly as `Schoenflies.PrePolygon` is
`Schoenflies.ClosedPolygon` with it removed. Realization produces one of these; normalization
turns it into a `PolyArc`. -/

/-- A simple polygonal arc presented by its vertex list, with redundant vertices allowed:
`Schoenflies.PolyArc` less its `corner` field. -/
structure PreArc (n : ℕ) where
  /-- The vertices, in order along the arc. Only `vertex 0, …, vertex (n + 1)` are on it. -/
  vertex : ℕ → Plane
  /-- The vertices are distinct. -/
  vertex_inj : Function.Injective vertex
  /-- Simplicity: an edge meets any other edge only at one of its own endpoints. -/
  edges_meet : ∀ i ≤ n, ∀ j ≤ n, i ≠ j →
    segment ℝ (vertex i) (vertex (i + 1)) ∩ segment ℝ (vertex j) (vertex (j + 1)) ⊆
      {vertex i, vertex (i + 1)}

namespace PreArc

variable {n i j k : ℕ}

/-- Edge `i` of the arc. -/
def edge (A : PreArc n) (i : ℕ) : Set Plane := segment ℝ (A.vertex i) (A.vertex (i + 1))

/-- The carrier of the arc: the union of its `n + 1` edges. -/
def carrier (A : PreArc n) : Set Plane := ⋃ i, ⋃ (_ : i ≤ n), A.edge i

variable {A : PreArc n}

theorem mem_carrier_iff {x : Plane} : x ∈ A.carrier ↔ ∃ i ≤ n, x ∈ A.edge i := mem_iUnion_le_nat

theorem edge_subset_carrier (hi : i ≤ n) : A.edge i ⊆ A.carrier :=
  fun _ hx => mem_carrier_iff.2 ⟨i, hi, hx⟩

theorem vertex_ne : A.vertex i ≠ A.vertex (i + 1) := fun h => by
  have := A.vertex_inj h; omega

/-! ### Deleting a redundant vertex

The blueprint's opening move in the strip lemma, "delete redundant vertices at which two
consecutive edges are collinear", as an operation rather than an invariant. -/

/-- **A redundant vertex is interior to the segment joining its neighbours**, so the two edges
at it merge into a single one. This is `Schoenflies.PrePolygon.mem_openSegment_of_det_eq_zero'`
read on a linear index. -/
theorem edge_union_of_det_eq_zero (A : PreArc n) (hi : i < n)
    (hdet : det (A.vertex i - A.vertex (i + 1)) (A.vertex (i + 1 + 1) - A.vertex (i + 1)) = 0) :
    segment ℝ (A.vertex i) (A.vertex (i + 1 + 1)) = A.edge i ∪ A.edge (i + 1) :=
  segment_split (openSegment_subset_segment ℝ _ _
    (PrePolygon.mem_openSegment_of_det_eq_zero' vertex_ne
      (fun h => by have := A.vertex_inj h; omega)
      (A.edges_meet i (by omega) (i + 1) (by omega) (by omega)) hdet))

/-- The middle vertex of a merge lies on no other edge: it is an end of edge `i`, and an edge
meeting edge `i` there would have it as one of its own ends. -/
theorem vertex_notMem_edge (A : PreArc n) (hi : i < n) (hk : k ≤ n) (hk1 : k ≠ i)
    (hk2 : k ≠ i + 1) : A.vertex (i + 1) ∉ A.edge k := by
  intro hmem
  have h := A.edges_meet k hk i (by omega) hk1 ⟨hmem, right_mem_segment ℝ _ _⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h <;> exact absurd (A.vertex_inj h) (by omega)

/-- **The shortened vertex list is still simple.** The merged edge is the union of the two it
replaces, and the only point that could escape the two-point bound — the deleted vertex — lies
on no other edge. -/
theorem skip_edges_meet (A : PreArc (n + 1)) (hi : i < n + 1)
    (hdet : det (A.vertex i - A.vertex (i + 1)) (A.vertex (i + 1 + 1) - A.vertex (i + 1)) = 0) :
    ∀ j ≤ n, ∀ k ≤ n, j ≠ k →
      segment ℝ (A.vertex (skipIdx i j)) (A.vertex (skipIdx i (j + 1))) ∩
          segment ℝ (A.vertex (skipIdx i k)) (A.vertex (skipIdx i (k + 1))) ⊆
        {A.vertex (skipIdx i j), A.vertex (skipIdx i (j + 1))} := by
  -- Away from `i` the new edge is an old one; at `i` it is the union of two old ones.
  have hplain : ∀ l, l ≠ i →
      segment ℝ (A.vertex (skipIdx i l)) (A.vertex (skipIdx i (l + 1))) = A.edge (skipIdx i l) :=
    fun l hl => by rw [skipIdx_succ hl]; rfl
  have hmerge : segment ℝ (A.vertex (skipIdx i i)) (A.vertex (skipIdx i (i + 1)))
      = A.edge i ∪ A.edge (i + 1) := by
    rw [skipIdx_of_le (le_refl i), skipIdx_of_lt (Nat.lt_succ_self i)]
    exact A.edge_union_of_det_eq_zero hi hdet
  have hle : ∀ l ≤ n, skipIdx i l ≤ n + 1 := by
    intro l hl; simp only [skipIdx]; split_ifs <;> omega
  intro j hj k hk hjk z hz
  by_cases hji : i = j
  · -- The merged edge on the left: the deleted vertex has to be ruled out by hand.
    subst hji
    have hk1 : skipIdx i k ≠ i := skipIdx_ne_left (Ne.symm hjk)
    have hk2 : skipIdx i k ≠ i + 1 := skipIdx_ne_right i k
    rw [skipIdx_of_le (le_refl i), skipIdx_of_lt (Nat.lt_succ_self i)]
    have hzk : z ∈ A.edge (skipIdx i k) := by
      rw [← hplain k (Ne.symm hjk)]; exact hz.2
    have hzj : z ∈ A.edge i ∪ A.edge (i + 1) := hmerge ▸ hz.1
    rcases hzj with hzj | hzj
    · have h := A.edges_meet i (by omega) (skipIdx i k) (hle k hk) (Ne.symm hk1) ⟨hzj, hzk⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact absurd (h ▸ hzk) (A.vertex_notMem_edge hi (hle k hk) hk1 hk2)
    · have h := A.edges_meet (i + 1) (by omega) (skipIdx i k) (hle k hk)
        (fun he => hk2 he.symm) ⟨hzj, hzk⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
      rcases h with h | h
      · exact absurd (h ▸ hzk) (A.vertex_notMem_edge hi (hle k hk) hk1 hk2)
      · exact Or.inr h
  · -- An untouched edge on the left: the bound is one instance of `edges_meet`.
    have hji' : j ≠ i := fun he => hji he.symm
    rw [skipIdx_succ hji']
    have hzj : z ∈ A.edge (skipIdx i j) := (hplain j hji') ▸ hz.1
    by_cases hki : i = k
    · subst hki
      have hj1 : skipIdx i j ≠ i := skipIdx_ne_left hji'
      have hj2 : skipIdx i j ≠ i + 1 := skipIdx_ne_right i j
      rcases (hmerge ▸ hz.2 : z ∈ A.edge i ∪ A.edge (i + 1)) with hzk | hzk
      · exact A.edges_meet (skipIdx i j) (hle j hj) i (by omega) hj1 ⟨hzj, hzk⟩
      · exact A.edges_meet (skipIdx i j) (hle j hj) (i + 1) (by omega) hj2 ⟨hzj, hzk⟩
    · have hki' : k ≠ i := fun he => hki he.symm
      have hzk : z ∈ A.edge (skipIdx i k) := (hplain k hki') ▸ hz.2
      exact A.edges_meet (skipIdx i j) (hle j hj) (skipIdx i k) (hle k hk)
        (fun he => hjk (skipIdx_injective i he)) ⟨hzj, hzk⟩

/-- **The vertex list with a redundant vertex deleted.** -/
def deleteVertex (A : PreArc (n + 1)) (hi : i < n + 1)
    (hdet : det (A.vertex i - A.vertex (i + 1)) (A.vertex (i + 1 + 1) - A.vertex (i + 1)) = 0) :
    PreArc n where
  vertex k := A.vertex (skipIdx i k)
  vertex_inj := A.vertex_inj.comp (skipIdx_injective i)
  edges_meet := A.skip_edges_meet hi hdet

@[simp] theorem deleteVertex_vertex (A : PreArc (n + 1)) (hi : i < n + 1)
    (hdet : det (A.vertex i - A.vertex (i + 1)) (A.vertex (i + 1 + 1) - A.vertex (i + 1)) = 0)
    (k : ℕ) : (A.deleteVertex hi hdet).vertex k = A.vertex (skipIdx i k) := rfl

theorem deleteVertex_vertex_zero (A : PreArc (n + 1)) (hi : i < n + 1)
    (hdet : det (A.vertex i - A.vertex (i + 1)) (A.vertex (i + 1 + 1) - A.vertex (i + 1)) = 0) :
    (A.deleteVertex hi hdet).vertex 0 = A.vertex 0 := by
  rw [deleteVertex_vertex, skipIdx_of_le (Nat.zero_le i)]

theorem deleteVertex_vertex_last (A : PreArc (n + 1)) (hi : i < n + 1)
    (hdet : det (A.vertex i - A.vertex (i + 1)) (A.vertex (i + 1 + 1) - A.vertex (i + 1)) = 0) :
    (A.deleteVertex hi hdet).vertex (n + 1) = A.vertex (n + 1 + 1) := by
  rw [deleteVertex_vertex, skipIdx_of_lt (by omega)]

/-- **Deleting a redundant vertex does not move the arc.** -/
theorem carrier_deleteVertex (A : PreArc (n + 1)) (hi : i < n + 1)
    (hdet : det (A.vertex i - A.vertex (i + 1)) (A.vertex (i + 1 + 1) - A.vertex (i + 1)) = 0) :
    (A.deleteVertex hi hdet).carrier = A.carrier := by
  have hplain : ∀ l, l ≠ i → (A.deleteVertex hi hdet).edge l = A.edge (skipIdx i l) :=
    fun l hl => by rw [edge, deleteVertex_vertex, deleteVertex_vertex, skipIdx_succ hl]; rfl
  have hmerge : (A.deleteVertex hi hdet).edge i = A.edge i ∪ A.edge (i + 1) := by
    rw [edge, deleteVertex_vertex, deleteVertex_vertex, skipIdx_of_le (le_refl i),
      skipIdx_of_lt (Nat.lt_succ_self i)]
    exact A.edge_union_of_det_eq_zero hi hdet
  refine Set.Subset.antisymm (fun z hz => ?_) (fun z hz => ?_)
  · obtain ⟨l, hl, hzl⟩ := mem_carrier_iff.1 hz
    by_cases hli : l = i
    · subst hli
      rcases (hmerge ▸ hzl : z ∈ A.edge l ∪ A.edge (l + 1)) with h | h
      exacts [edge_subset_carrier (by omega) h, edge_subset_carrier (by omega) h]
    · refine edge_subset_carrier (show skipIdx i l ≤ n + 1 by simp only [skipIdx]; split_ifs <;>
        omega) ((hplain l hli) ▸ hzl)
  · obtain ⟨l, hl, hzl⟩ := mem_carrier_iff.1 hz
    rcases Nat.lt_trichotomy l i with hlt | heq | hgt
    · refine mem_carrier_iff.2 ⟨l, by omega, ?_⟩
      rw [hplain l (by omega), skipIdx_of_le (by omega)]
      exact hzl
    · exact mem_carrier_iff.2 ⟨i, by omega, hmerge ▸ Or.inl (heq ▸ hzl)⟩
    · rcases Nat.lt_or_ge (i + 1) l with hlt' | hle'
      · refine mem_carrier_iff.2 ⟨l - 1, by omega, ?_⟩
        rw [hplain (l - 1) (by omega), skipIdx_of_lt (by omega), show l - 1 + 1 = l by omega]
        exact hzl
      · exact mem_carrier_iff.2 ⟨i, by omega, hmerge ▸ Or.inr (show l = i + 1 by omega ▸ hzl)⟩

/-- **Every `PreArc` normalizes to a `PolyArc` with the same carrier and the same two extreme
vertices.** This is the blueprint's "delete redundant vertices at which two consecutive edges are
collinear", run to completion. Unlike the closed case the induction can never get stuck: a
one-edge arc satisfies `corner` vacuously. -/
theorem exists_polyArc : ∀ (n : ℕ) (A : PreArc n), ∃ (m : ℕ) (B : PolyArc m),
    B.carrier = A.carrier ∧ B.vertex 0 = A.vertex 0 ∧ B.vertex (m + 1) = A.vertex (n + 1) := by
  intro n
  induction n with
  | zero =>
      intro A
      exact ⟨0, ⟨A.vertex, A.vertex_inj, A.edges_meet, fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
        rfl, rfl, rfl⟩
  | succ n ih =>
      intro A
      by_cases hc : ∀ i < n + 1,
          det (A.vertex i - A.vertex (i + 1)) (A.vertex (i + 2) - A.vertex (i + 1)) ≠ 0
      · exact ⟨n + 1, ⟨A.vertex, A.vertex_inj, A.edges_meet, hc⟩, rfl, rfl, rfl⟩
      · push Not at hc
        obtain ⟨i, hi, hdet⟩ := hc
        obtain ⟨m, B, hcar, h0, hlast⟩ := ih (A.deleteVertex hi hdet)
        exact ⟨m, B, by rw [hcar, carrier_deleteVertex],
          by rw [h0, deleteVertex_vertex_zero], by rw [hlast, deleteVertex_vertex_last]⟩

end PreArc

/-! ## From a clean presentation to a linear vertex list

The arc reaches an end of a piece at finitely many parameters. Between two consecutive ones it
runs through one whole piece interior — the gap image is connected and misses the ends, so it
lies in one interior; and the interior, being connected and covered by the closed gap images,
lies in that one gap. So the ends, listed in the order the arc reaches them, are the vertex list
of a `PreArc` whose edges are the pieces.

The parameter set is taken inside `[0, 1)`, exactly as in the closed case, so that
`Schoenflies.parNext` of the last index is `1` by definition. That is not a trick: `f 1 = b` is
the last vertex, and this is what puts it there. Both `a` and `b` are forced onto the cut list,
which is what makes `0` a parameter and `b` an end of a piece. -/

/-- **A simple polygonal arc is the carrier of a vertex list.** The arc analogue of
`Schoenflies.exists_prePolygon_of_isJordanCurve`. -/
theorem exists_preArc_of_isArcBetween {P : Set Plane} {a b : Plane}
    (hP : IsArcBetween P a b) (hpoly : IsPolygonal P) :
    ∃ (n : ℕ) (A : PreArc n), A.carrier = P ∧ A.vertex 0 = a ∧ A.vertex (n + 1) = b := by
  classical
  obtain ⟨f, hcont, hinj, hfP, hf0, hf1⟩ := hP
  have hIco : ∀ s ∈ Ico (0 : ℝ) 1, s ∈ I := fun s hs => ⟨hs.1, hs.2.le⟩
  have hmemP : ∀ s ∈ I, f s ∈ P := fun s hs => hfP ▸ ⟨s, hs, rfl⟩
  have haP : a ∈ P := by rw [← hf0]; exact hmemP 0 zero_mem_I
  have hbP : b ∈ P := by rw [← hf1]; exact hmemP 1 one_mem_I
  have hab : a ≠ b := by
    rw [← hf0, ← hf1]
    exact fun he => absurd (hinj zero_mem_I one_mem_I he) (by norm_num)
  -- Both endpoints of the arc are forced to be ends of pieces.
  obtain ⟨Q, hQ, hextra⟩ := exists_isClean hpoly haP hbP hab [a, b]
  obtain ⟨Ra, hRa, hRaend⟩ := hextra a (by simp) haP
  obtain ⟨Rb, hRb, hRbend⟩ := hextra b (by simp) hbP
  have h0V : f 0 ∈ endSet Q := by rw [hf0]; exact ⟨Ra, hRa, hRaend⟩
  have h1V : f 1 ∈ endSet Q := by rw [hf1]; exact ⟨Rb, hRb, hRbend⟩
  -- Every point of the arc away from the ends is reached strictly before the far endpoint.
  have hsurj : ∀ z ∈ P \ endSet Q, ∃ s ∈ Ico (0 : ℝ) 1, f s = z := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ I, f s = z := by rw [← hfP] at hz; exact hz.1
    refine ⟨s, ⟨hs.1, ?_⟩, rfl⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact absurd h1V hz.2
    · exact hlt
  -- The parameters at which the arc is at an end of a piece, before the far endpoint.
  have hTfin : {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ f t ∈ endSet Q}.Finite := by
    refine Set.Finite.of_finite_image (f := f) ((finite_endSet Q).subset ?_)
      (hinj.mono fun t ht => hIco t ht.1)
    rintro x ⟨t, ht, rfl⟩
    exact ht.2
  obtain ⟨n, hcard⟩ : ∃ n, hTfin.toFinset.card = n := ⟨_, rfl⟩
  set TF : Finset ℝ := hTfin.toFinset with hTFdef
  have hmemTF : ∀ t : ℝ, t ∈ TF ↔ (t ∈ Ico (0 : ℝ) 1 ∧ f t ∈ endSet Q) := by
    intro t; rw [hTFdef, Set.Finite.mem_toFinset]; exact Iff.rfl
  have hTle : ∀ s ∈ TF, s ∈ Ico (0 : ℝ) 1 := fun s hs => ((hmemTF s).1 hs).1
  have h0TF : (0 : ℝ) ∈ TF := (hmemTF 0).2 ⟨⟨le_refl 0, by norm_num⟩, h0V⟩
  set tp : Fin n → ℝ := par TF hcard with htp
  set nx : Fin n → ℝ := parNext TF hcard with hnx
  -- Both ends of every gap are ends of pieces; for the last gap the right end is `f 1 = b`.
  have htpV : ∀ i : Fin n, f (tp i) ∈ endSet Q := fun i =>
    ((hmemTF _).1 (par_mem hcard i)).2
  have hnxV : ∀ i : Fin n, f (nx i) ∈ endSet Q := by
    intro i
    rw [hnx, parNext]
    split_ifs with hi
    · exact ((hmemTF _).1 (Finset.orderEmbOfFin_mem _ _ _)).2
    · exact h1V
  have hlt : ∀ i : Fin n, tp i < nx i := fun i => par_lt_parNext hcard hTle i
  have hIcc : ∀ i : Fin n, Icc (tp i) (nx i) ⊆ I := fun i => gapClosure_subset_I hcard hTle i
  have hIoo : ∀ i : Fin n, Ioo (tp i) (nx i) ⊆ Ico (0 : ℝ) 1 := fun i =>
    gap_subset_Ico hcard hTle i
  set G : Fin n → Set Plane := fun i => f '' Ioo (tp i) (nx i) with hG
  set Z : Fin n → Set Plane := fun i => f '' Icc (tp i) (nx i) with hZ
  have hGne : ∀ i, (G i).Nonempty := fun i => ((Set.nonempty_Ioo.2 (hlt i)).image f)
  have hGconn : ∀ i, IsPreconnected (G i) := fun i =>
    isPreconnected_Ioo.image f (hcont.mono (fun s hs => hIcc i (Ioo_subset_Icc_self hs)))
  have hGdiff : ∀ i, G i ⊆ P \ endSet Q := by
    rintro i z ⟨s, hs, rfl⟩
    refine ⟨hmemP s (hIcc i (Ioo_subset_Icc_self hs)), fun hzV => ?_⟩
    exact notMem_of_mem_gap hcard hs ((hmemTF s).2 ⟨hIoo i hs, hzV⟩)
  have hZcompact : ∀ i, IsCompact (Z i) := fun i =>
    isCompact_image_of_subset_I hcont (hIcc i) isClosed_Icc
  have hZeq : ∀ i, Z i = G i ∪ {f (tp i), f (nx i)} := by
    intro i
    simp only [hZ, hG]
    rw [Icc_eq_Ioo_union_ends (hlt i).le, Set.image_union, Set.image_pair]
  have hZdiff : ∀ i, Z i ∩ (P \ endSet Q) = G i := by
    intro i
    refine Set.Subset.antisymm ?_ (fun z hz => ⟨(hZeq i) ▸ Or.inl hz, hGdiff i hz⟩)
    rintro z ⟨hzZ, hzC, hzV⟩
    rcases (hZeq i) ▸ hzZ with hz | hz
    · exact hz
    · rcases hz with rfl | rfl
      exacts [absurd (htpV i) hzV, absurd (hnxV i) hzV]
  have hGdisj : ∀ i j : Fin n, i ≠ j → G i ∩ G j = ∅ := by
    intro i j hij
    refine Set.eq_empty_of_forall_notMem ?_
    rintro z ⟨⟨s, hs, rfl⟩, t, ht, hts⟩
    have := hinj (hIco _ (hIoo j ht)) (hIco _ (hIoo i hs)) hts
    exact Set.disjoint_left.1 (gap_disjoint hcard hij) hs (this ▸ ht)
  -- The gaps cover the arc away from the ends of the pieces.
  have hcov : (⋃ i, G i) = P \ endSet Q := by
    refine Set.Subset.antisymm (Set.iUnion_subset hGdiff) (fun z hz => ?_)
    obtain ⟨s, hs, rfl⟩ := hsurj z hz
    obtain ⟨i, hi⟩ := exists_mem_gap hcard hTle h0TF hs
      (fun hsT => hz.2 ((hmemTF s).1 hsT).2)
    exact Set.mem_iUnion.2 ⟨i, ⟨s, hi, rfl⟩⟩
  -- Each gap image lies in one piece interior.
  have hchoose : ∀ i, ∃ R ∈ Q, G i ⊆ R.interior := fun i =>
    hQ.preconnected_subset_interior (hGconn i) (hGne i) (hGdiff i)
  choose pc hpcQ hpcsub using hchoose
  -- And is the whole of it: the interior is connected and covered by the closed gap images.
  have hpceq : ∀ i, (pc i).interior = G i := by
    intro i
    refine Set.Subset.antisymm ?_ (hpcsub i)
    set W : Set Plane := ⋃ j ∈ ({i}ᶜ : Set (Fin n)), Z j with hW
    have hWclosed : IsClosed W :=
      Set.Finite.isClosed_biUnion (Set.toFinite _) fun j _ => (hZcompact j).isClosed
    have hAdiff : (pc i).interior ⊆ P \ endSet Q := by
      rw [hQ.diff_endSet_eq]
      exact fun z hz => Set.mem_iUnion₂.2 ⟨pc i, hpcQ i, hz⟩
    have hAZ : (pc i).interior ⊆ Z i ∪ W := by
      intro z hz
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov.symm ▸ hAdiff hz)
      by_cases hji : j = i
      · exact Or.inl ((hZeq i) ▸ Or.inl (hji ▸ hj))
      · exact Or.inr (Set.mem_iUnion₂.2 ⟨j, hji, (hZeq j) ▸ Or.inl hj⟩)
    have hGW : ∀ z ∈ G i, z ∉ W := by
      intro z hz hzW
      obtain ⟨j, hji, hzj⟩ := Set.mem_iUnion₂.1 hzW
      have : z ∈ G j := (hZdiff j) ▸ ⟨hzj, hGdiff i hz⟩
      exact Set.eq_empty_iff_forall_notMem.1 (hGdisj i j (Ne.symm hji)) z ⟨hz, this⟩
    have hcover2 : (pc i).interior ⊆ Wᶜ ∪ (Z i)ᶜ := by
      intro z hz
      by_cases hzW : z ∈ W
      · exact Or.inr fun hzZ => hGW z ((hZdiff i) ▸ ⟨hzZ, hAdiff hz⟩) hzW
      · exact Or.inl hzW
    have hnone : ¬ ((pc i).interior ∩ (Wᶜ ∩ (Z i)ᶜ)).Nonempty := by
      rintro ⟨z, hz, hzW, hzZ⟩
      rcases hAZ hz with h | h
      exacts [hzZ h, hzW h]
    have hconv : IsPreconnected ((pc i).interior) := (convex_openSegment _ _).isPreconnected
    obtain ⟨z₀, hz₀⟩ := hGne i
    have hAu : ((pc i).interior ∩ Wᶜ).Nonempty := ⟨z₀, hpcsub i hz₀, hGW z₀ hz₀⟩
    have hnotv : ¬ ((pc i).interior ∩ (Z i)ᶜ).Nonempty := fun hv =>
      hnone (hconv _ _ hWclosed.isOpen_compl (hZcompact i).isClosed.isOpen_compl hcover2 hAu hv)
    intro z hz
    have hzZ : z ∈ Z i := by
      by_contra hzZ
      exact hnotv ⟨z, hz, hzZ⟩
    exact (hZdiff i) ▸ ⟨hzZ, hAdiff hz⟩
  -- The correspondence between gaps and pieces is a bijection.
  have hpcinj : Function.Injective pc := by
    intro i j hij
    by_contra hne'
    obtain ⟨z, hz⟩ := hGne i
    have hzj : z ∈ G j := by rw [← hpceq j, ← hij, hpceq i]; exact hz
    exact Set.eq_empty_iff_forall_notMem.1 (hGdisj i j hne') z ⟨hz, hzj⟩
  have hpcsurj : ∀ R ∈ Q, ∃ i, pc i = R := by
    intro R hR
    have hx : (1 / 2 : ℝ) • R.1 + (1 / 2 : ℝ) • R.2 ∈ R.interior :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hxd : (1 / 2 : ℝ) • R.1 + (1 / 2 : ℝ) • R.2 ∈ P \ endSet Q := by
      rw [hQ.diff_endSet_eq]; exact Set.mem_iUnion₂.2 ⟨R, hR, hx⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov.symm ▸ hxd)
    refine ⟨i, ?_⟩
    by_contra hne'
    exact hQ.interiors (pc i) (hpcQ i) R hR hne' _ (hpceq i ▸ hi) hx
  -- The ends of the piece are the two ends of the gap.
  have hends : ∀ i, ((pc i).1 = f (tp i) ∧ (pc i).2 = f (nx i)) ∨
      ((pc i).1 = f (nx i) ∧ (pc i).2 = f (tp i)) := by
    intro i
    have hnd : (pc i).1 ≠ (pc i).2 := hQ.nondeg _ (hpcQ i)
    have hclosure : (pc i).seg ⊆ Z i := by
      have hcl : closure ((pc i).interior) ⊆ Z i := by
        rw [hpceq i]
        exact closure_minimal (fun z hz => (hZeq i) ▸ Or.inl hz) (hZcompact i).isClosed
      rwa [Piece.interior, closure_openSegment] at hcl
    have hmem : ∀ z, z = (pc i).1 ∨ z = (pc i).2 → z = f (tp i) ∨ z = f (nx i) := by
      intro z hz
      have hzseg : z ∈ (pc i).seg := by
        rcases hz with rfl | rfl
        exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
      rcases (hZeq i) ▸ hclosure hzseg with hzG | hzE
      · exfalso
        rw [← hpceq i] at hzG
        rcases hz with rfl | rfl
        exacts [hnd (left_mem_openSegment_iff.1 hzG), hnd (right_mem_openSegment_iff.1 hzG)]
      · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hzE
    exact pair_eq_of_mem_pair hnd (hmem _ (Or.inl rfl)) (hmem _ (Or.inr rfl))
  have hpcseg : ∀ i, (pc i).seg = segment ℝ (f (tp i)) (f (nx i)) := by
    intro i
    rcases hends i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Piece.seg, h1, h2]
    · rw [Piece.seg, h1, h2, segment_symm]
  -- There is at least one gap, and the first one starts at `0`.
  have hn0 : 0 < n := par_card_pos hcard h0TF
  have htp0 : tp ⟨0, hn0⟩ = 0 := par_zero hcard hTle h0TF
  -- The linear vertex list: the ends, in the order the arc reaches them, and then `b`.
  set vf : ℕ → Plane := fun k => if h : k < n then f (par TF hcard ⟨k, h⟩) else b with hvf
  have hvflt : ∀ (k : ℕ) (hk : k < n), vf k = f (tp ⟨k, hk⟩) := by
    intro k hk; rw [hvf]; simp only [dite_eq_left hk, htp]
  have hvfn : vf n = b := by rw [hvf]; simp only [dite_eq_right (lt_irrefl n)]
  -- `f 1 = b` is the right end of the last gap, so the list has the right successor at each step.
  have hvfsucc : ∀ (k : ℕ) (hk : k < n), vf (k + 1) = f (nx ⟨k, hk⟩) := by
    intro k hk
    by_cases hk1 : k + 1 < n
    · rw [hvflt (k + 1) hk1, htp, hnx, parNext,
        dite_eq_left (show (⟨k, hk⟩ : Fin n).val + 1 < n from hk1)]
      rfl
    · have : k + 1 = n := by omega
      rw [this, hvfn, hnx, parNext,
        dite_eq_right (show ¬ ((⟨k, hk⟩ : Fin n).val + 1 < n) from hk1), hf1]
  -- The vertex list is injective on `{0, …, n}`: `f` is, and the parameters are increasing.
  have hvfinj : ∀ i < n + 1, ∀ j < n + 1, vf i = vf j → i = j := by
    have hkey : ∀ i < n, ∀ j < n, vf i = vf j → i = j := by
      intro i hi j hj he
      rw [hvflt i hi, hvflt j hj] at he
      have h1 := hinj (hIco _ (hTle _ (par_mem hcard ⟨i, hi⟩)))
        (hIco _ (hTle _ (par_mem hcard ⟨j, hj⟩))) he
      exact congrArg Fin.val ((TF.orderEmbOfFin hcard).injective h1)
    have hlast : ∀ i < n, vf i ≠ vf n := by
      intro i hi he
      rw [hvflt i hi, hvfn, ← hf1] at he
      have h1 := hinj (hIco _ (hTle _ (par_mem hcard ⟨i, hi⟩))) one_mem_I he
      exact absurd (h1 ▸ (hTle _ (par_mem hcard ⟨i, hi⟩)).2) (lt_irrefl 1)
    intro i hi j hj he
    rcases Nat.lt_or_ge i n with hi' | hi'
    · rcases Nat.lt_or_ge j n with hj' | hj'
      · exact hkey i hi' j hj' he
      · exact absurd (show j = n by omega ▸ he) (hlast i hi')
    · rcases Nat.lt_or_ge j n with hj' | hj'
      · exact absurd (show i = n by omega ▸ he.symm) (hlast j hj')
      · omega
  obtain ⟨w, hwinj, hwval⟩ := exists_injective_extend vf hvfinj
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- Edge `i` of the list is piece `i`.
  have hwedge : ∀ (i : ℕ) (hi : i < m + 1),
      segment ℝ (w i) (w (i + 1)) = (pc ⟨i, hi⟩).seg := by
    intro i hi
    rw [hwval i (by omega), hwval (i + 1) (by omega), hvflt i hi, hvfsucc i hi, hpcseg]
  -- Simplicity, transported from the clean presentation.
  have hmeet : ∀ i ≤ m, ∀ j ≤ m, i ≠ j →
      segment ℝ (w i) (w (i + 1)) ∩ segment ℝ (w j) (w (j + 1)) ⊆ {w i, w (i + 1)} := by
    intro i hi j hj hij
    rw [hwedge i (by omega), hwedge j (by omega)]
    have hne' : pc ⟨i, by omega⟩ ≠ pc ⟨j, by omega⟩ := fun he =>
      hij (congrArg Fin.val (hpcinj he))
    refine le_trans (hQ.seg_inter_subset (hpcQ _) (hpcQ _) hne') ?_
    have hwi : w i = f (tp ⟨i, by omega⟩) := by rw [hwval i (by omega), hvflt i (by omega)]
    have hwi' : w (i + 1) = f (nx ⟨i, by omega⟩) := by
      rw [hwval (i + 1) (by omega), hvfsucc i (by omega)]
    rcases hends ⟨i, by omega⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, ← hwi, ← hwi']
    · rw [h1, h2, ← hwi, ← hwi', Set.pair_comm]
  -- The carrier is the union of the pieces, which is the arc.
  have hcarrier : (⋃ i, ⋃ (_ : i ≤ m), segment ℝ (w i) (w (i + 1))) = P := by
    rw [← hQ.cover_eq]
    refine Set.Subset.antisymm (fun z hz => ?_) (fun z hz => ?_)
    · obtain ⟨i, hi, hzi⟩ := mem_iUnion_le_nat.1 hz
      rw [hwedge i (by omega)] at hzi
      exact mem_cover (hpcQ _) hzi
    · obtain ⟨R, hR, hzR⟩ := ClosedPolygon.exists_of_mem_cover hz
      obtain ⟨i, rfl⟩ := hpcsurj R hR
      refine mem_iUnion_le_nat.2 ⟨i.val, by omega, ?_⟩
      rw [hwedge i.val i.isLt]
      exact hzR
  have hzero : w 0 = a := by rw [hwval 0 (by omega), hvflt 0 hn0, htp0, hf0]
  have hlastv : w (m + 1) = b := by rw [hwval (m + 1) (by omega), hvfn]
  exact ⟨m, ⟨w, hwinj, hmeet⟩, hcarrier, hzero, hlastv⟩

/-! ## The realization theorem for arcs

Realization followed by normalization. This is the statement
`Schoenflies/ArcCollars.lean` names at the end of its file as the one thing it does not prove. -/

/-- **Every simple polygonal arc is the carrier of a `PolyArc`.** The arc analogue of
`Schoenflies.exists_closedPolygon`, and the discharge of `Schoenflies.IsPolyArcCarrier`.

No `a ≠ b` hypothesis is needed: an arc between two points has them distinct, because its
parametrisation is injective on `[0, 1]`. -/
theorem isPolyArcCarrier_of_isPolygonal {P : Set Plane} {a b : Plane}
    (hP : IsArcBetween P a b) (hpoly : IsPolygonal P) : IsPolyArcCarrier P a b := by
  obtain ⟨n, A, hcar, h0, hlast⟩ := exists_preArc_of_isArcBetween hP hpoly
  obtain ⟨m, B, hcar', h0', hlast'⟩ := PreArc.exists_polyArc n A
  exact ⟨m, B, by rw [hcar', hcar], by rw [h0', h0], by rw [hlast', hlast]⟩

/-- **Blueprint Lemma 1.8 (b) for a set-level simple polygonal arc**, with nothing left
standing. This is `Schoenflies.hasArcCollars` with its presentation hypothesis discharged. -/
theorem hasArcCollars_of_isPolygonal {D P : Set Plane} {a b : Plane} (hD : IsOpen D)
    (ha : a ∉ D) (hb : b ∉ D) (hPD : P \ {a, b} ⊆ D)
    (hP : IsArcBetween P a b) (hpoly : IsPolygonal P) : HasArcCollars D P :=
  hasArcCollars hD ha hb hPD (isPolyArcCarrier_of_isPolygonal hP hpoly)

/-- **Lemma "At most two sides" for a set-level simple polygonal arc** (`lem:crosscut-at-most-two`),
with nothing left standing. -/
theorem crosscut_at_most_two_of_isPolygonal {D P : Set Plane} {a b : Plane}
    (hDopen : IsOpen D) (hDconn : IsPreconnected D)
    (hP : IsArcBetween P a b) (hPpoly : IsPolygonal P)
    (ha : a ∉ D) (hb : b ∉ D) (hPD : P \ {a, b} ⊆ D) :
    ∃ zL ∈ D \ P, ∃ zR ∈ D \ P, ∀ x ∈ D \ P,
      x ∈ connectedComponentIn (D \ P) zL ∨ x ∈ connectedComponentIn (D \ P) zR :=
  crosscut_at_most_two hDopen hDconn hP hPpoly ha hb hPD
    (hasArcCollars_of_isPolygonal hDopen ha hb hPD hP hPpoly)

/-- **Lemma "At most two sides" in the form the crosscut theorem consumes**, with nothing left
standing. -/
theorem crosscut_components_exhaust_of_isPolygonal {D P : Set Plane} {a b v₁ v₂ : Plane}
    (hDopen : IsOpen D) (hDconn : IsPreconnected D)
    (hP : IsArcBetween P a b) (hPpoly : IsPolygonal P)
    (ha : a ∉ D) (hb : b ∉ D) (hPD : P \ {a, b} ⊆ D)
    (h₁ : v₁ ∈ D \ P) (h₂ : v₂ ∈ D \ P)
    (hne : connectedComponentIn (D \ P) v₁ ≠ connectedComponentIn (D \ P) v₂) :
    ∀ x ∈ D \ P, x ∈ connectedComponentIn (D \ P) v₁ ∨ x ∈ connectedComponentIn (D \ P) v₂ :=
  crosscut_components_exhaust hDopen hDconn hP hPpoly ha hb hPD
    (hasArcCollars_of_isPolygonal hDopen ha hb hPD hP hPpoly) h₁ h₂ hne

/-! ## The collar hypothesis at the call site of `thm:general-crosscut`

`Schoenflies.IsCrosscut` carries exactly what the discharge needs: `P` is an arc from `p` to `q`,
`P` is polygonal, and `P ∖ {p, q}` lies in `inside C`, whose openness comes from the curve being
closed. So `hcollars` is never again a hypothesis of the crosscut theorem — only `thm:jordan`
is. -/

variable {C P A₁ A₂ : Set Plane} {p q : Plane}

/-- **The collar hypothesis of `thm:general-crosscut`, discharged.** -/
theorem IsCrosscut.hasArcCollars (h : IsCrosscut C P p q) : HasArcCollars (inside C) P :=
  Schoenflies.hasArcCollars (isOpen_inside h.curve.isClosed) h.left_notMem_inside
    h.right_notMem_inside h.sdiff_subset (isPolyArcCarrier_of_isPolygonal h.arc h.polygonal)

/-- **Theorem "Crosscut theorem", first sentence** (`thm:general-crosscut`), with the collar
hypothesis discharged: only `thm:jordan` is left. -/
theorem general_crosscut' (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    inside C \ P = inside (A₁ ∪ P) ∪ inside (A₂ ∪ P) ∧
      Disjoint (inside (A₁ ∪ P)) (inside (A₂ ∪ P)) ∧
      (inside (A₁ ∪ P)).Nonempty ∧ (inside (A₂ ∪ P)).Nonempty ∧
      inside (A₁ ∪ P) ≠ inside (A₂ ∪ P) ∧
      (∀ z ∈ inside (A₁ ∪ P), connectedComponentIn (inside C \ P) z = inside (A₁ ∪ P)) ∧
      (∀ z ∈ inside (A₂ ∪ P), connectedComponentIn (inside C \ P) z = inside (A₂ ∪ P)) ∧
      (∀ z ∈ inside C \ P, connectedComponentIn (inside C \ P) z = inside (A₁ ∪ P) ∨
        connectedComponentIn (inside C \ P) z = inside (A₂ ∪ P)) ∧
      closure (inside (A₁ ∪ P)) ∩ C = A₁ ∧ closure (inside (A₂ ∪ P)) ∩ C = A₂ :=
  general_crosscut hjordan h hcut h.hasArcCollars

/-- **Theorem "Crosscut theorem", second sentence** (`thm:general-crosscut`), with the collar
hypothesis discharged. -/
theorem general_crosscut_three_regions'
    (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    (C ∪ P)ᶜ = outside C ∪ inside (A₁ ∪ P) ∪ inside (A₂ ∪ P) ∧
      (∀ z ∈ outside C, connectedComponentIn (C ∪ P)ᶜ z = outside C) ∧
      (∀ z ∈ inside (A₁ ∪ P), connectedComponentIn (C ∪ P)ᶜ z = inside (A₁ ∪ P)) ∧
      (∀ z ∈ inside (A₂ ∪ P), connectedComponentIn (C ∪ P)ᶜ z = inside (A₂ ∪ P)) ∧
      (∀ z ∈ (C ∪ P)ᶜ, connectedComponentIn (C ∪ P)ᶜ z = outside C ∨
        connectedComponentIn (C ∪ P)ᶜ z = inside (A₁ ∪ P) ∨
        connectedComponentIn (C ∪ P)ᶜ z = inside (A₂ ∪ P)) ∧
      Disjoint (outside C) (inside (A₁ ∪ P)) ∧ Disjoint (outside C) (inside (A₂ ∪ P)) ∧
        Disjoint (inside (A₁ ∪ P)) (inside (A₂ ∪ P)) ∧
      outside C ≠ inside (A₁ ∪ P) ∧ outside C ≠ inside (A₂ ∪ P) ∧
        inside (A₁ ∪ P) ≠ inside (A₂ ∪ P) ∧
      frontier (outside C) = C ∧ frontier (inside (A₁ ∪ P)) = A₁ ∪ P ∧
        frontier (inside (A₂ ∪ P)) = A₂ ∪ P :=
  general_crosscut_three_regions hjordan h hcut h.hasArcCollars

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/PolyArcRealize.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/JordanClosed.lean ======
section


/-!
# Part I, with nothing assumed

The end of Part I. Everything below is already proved elsewhere; this module supplies the last
arguments and states the four headline theorems with no hypotheses at all, so that a consumer —
and the axiom audit — sees them in the form the blueprint states them.

Two hypotheses were carried, deliberately, across three waves of parallel work, under the
standing rule that a missing result is named rather than `sorry`-ed:

* `Schoenflies.SquaresTwoConnected`, in `Schoenflies/ArcComplement.lean` — a subdivided
  axis-parallel square boundary is 2-connected. Discharged by
  `Schoenflies.squaresTwoConnected` in `Schoenflies/SquareCycle.lean`.
* `Schoenflies.IsPolyArcCarrier`, in `Schoenflies/ArcCollars.lean` — every simple polygonal arc
  is the carrier of a `PolyArc`. Discharged by
  `Schoenflies.isPolyArcCarrier_of_isPolygonal` in `Schoenflies/PolyArcRealize.lean`, the arc
  analogue of the realization theorem that `Schoenflies/Realization.lean` proves for closed
  curves.

Discharging the first makes `thm:arc-complement`, and with it `lem:accessible-dense` and
`thm:jordan`. Supplying the second removes the collar hypothesis from
`lem:crosscut-at-most-two`, and with `thm:jordan` that finishes `thm:general-crosscut`.

## Blueprint

* `Schoenflies.arc_complement` — **`thm:arc-complement`**: the complement of a simple arc in
  the plane is connected.
* `Schoenflies.jordan_curve_theorem` — **`thm:jordan`**: a Jordan curve separates the plane
  into exactly two regions, one bounded and one unbounded, each with the curve as its boundary.
  Stated as `IsSeparating C`, the same predicate `thm:polygonal-jordan` uses, so that every
  consumer written against the polygonal case applies verbatim.
* `Schoenflies.crosscut_theorem`, `Schoenflies.crosscut_theorem_three_regions` —
  **`thm:general-crosscut`**.
-/

open Set

namespace Schoenflies

/-- **`thm:arc-complement`.** If `A` is a simple arc in the plane, then `ℝ² ∖ A` is connected. -/
theorem arc_complement {A : Set Plane} (hA : IsArc A) : IsConnected Aᶜ :=
  isConnected_compl_arc hA squaresTwoConnected

/-- **`thm:arc-complement`, the polygonal form.** Two distinct points off a simple arc are
joined, off the arc, by a simple polygonal arc. -/
theorem arc_complement_poly {A : Set Plane} (hA : IsArc A) {u w : Plane}
    (huw : u ≠ w) (hu : u ∉ A) (hw : w ∉ A) :
    ∃ P : Set Plane, IsPolygonal P ∧ IsArcBetween P u w ∧ P ⊆ Aᶜ :=
  exists_simple_poly_compl_arc hA squaresTwoConnected huw hu hw

/-- **`thm:jordan`, the Jordan curve theorem.** The complement of a Jordan curve has exactly two
regions, one bounded and one unbounded, and both have the curve as their boundary.

`IsSeparating` packages all of that, and is the same predicate the polygonal case
(`Schoenflies.ClosedPolygon.polygonal_jordan`) is stated through — so `Schoenflies.inside`,
`Schoenflies.outside` and the whole region API of `Schoenflies/CrosscutCells.lean` apply to a
general Jordan curve with nothing to transport. -/
theorem jordan_curve_theorem {C : Set Plane} (hC : IsJordanCurve C) : IsSeparating C :=
  hC.isSeparating fun _ hA => arc_complement hA

/-- **`thm:general-crosscut`, first sentence.** A polygonal crosscut of a Jordan domain cuts it
into exactly two components, the interiors of the two curves the crosscut makes with the two
arcs of `C`. The two sides are labelled by which arc of `C` their closure meets. -/
theorem crosscut_theorem {C P A₁ A₂ : Set Plane} {p q : Plane}
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    inside C \ P = inside (A₁ ∪ P) ∪ inside (A₂ ∪ P) ∧
      Disjoint (inside (A₁ ∪ P)) (inside (A₂ ∪ P)) ∧
      (inside (A₁ ∪ P)).Nonempty ∧ (inside (A₂ ∪ P)).Nonempty ∧
      inside (A₁ ∪ P) ≠ inside (A₂ ∪ P) ∧
      (∀ z ∈ inside (A₁ ∪ P), connectedComponentIn (inside C \ P) z = inside (A₁ ∪ P)) ∧
      (∀ z ∈ inside (A₂ ∪ P), connectedComponentIn (inside C \ P) z = inside (A₂ ∪ P)) ∧
      (∀ z ∈ inside C \ P, connectedComponentIn (inside C \ P) z = inside (A₁ ∪ P) ∨
        connectedComponentIn (inside C \ P) z = inside (A₂ ∪ P)) ∧
      closure (inside (A₁ ∪ P)) ∩ C = A₁ ∧ closure (inside (A₂ ∪ P)) ∩ C = A₂ :=
  general_crosscut' (fun _ hS => jordan_curve_theorem hS) h hcut

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/JordanClosed.lean ======
