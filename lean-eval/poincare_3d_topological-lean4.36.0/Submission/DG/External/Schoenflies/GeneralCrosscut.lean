-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/Schoenflies/CrosscutAtMostTwo.lean, DifferentialGeometry/External/Schoenflies/GeneralCrosscut.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.Schoenflies.Subarc
import Submission.DG.External.Schoenflies.Topology
import Submission.DG.External.Schoenflies.Polygonal
import Submission.DG.External.Schoenflies.Strip
import Submission.DG.External.Schoenflies.CrosscutCells
import Submission.DG.External.Schoenflies.TwoArcs

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/Schoenflies/CrosscutAtMostTwo.lean ======
section


/-!
# A crosscut cuts a region into at most two pieces

Lemma "At most two sides": if `D` is a region and `P` is a simple polygonal arc whose endpoints
lie *outside* `D` and whose remaining points lie in `D`, then `D ∖ P` has at most two
components. This is the missing half of the crosscut theorem — the crosscut-cells lemma
(`Schoenflies.crosscut_cells`) already exhibits two components, and this says there are no
others.

## "At most two" as a covering statement

Nothing here talks about the *set* of components. What is proved, and what the crosscut theorem
consumes, is the constructive form: two points `z_L, z_R` of `D ∖ P` such that every point of
`D ∖ P` lies in the component of one of them (`crosscut_at_most_two`). Handed two components
that are known to be distinct — which is exactly what the crosscut-cells lemma supplies — that
turns into "every point lies in one of *those* two" (`crosscut_components_exhaust`), which is
the sentence the crosscut theorem actually needs.

## The proof is a clopen argument, not the blueprint's path argument

The blueprint traces a polygonal arc `γ` from an arbitrary `x ∈ D ∖ P` to a reference point
`z₀ ∈ P`, takes the first point `z` of `γ` on `P`, and pushes `x` into a track of a strip around
the subarc of `P` from `z` to `z₀`. The first-hitting-point step is only there to *find* a point
of `D ∖ P` next to `P`; once one knows that a whole neighbourhood of every point of `P ∩ D` is
covered by the two components, the statement is a connectedness argument and no path is needed:

* `T`, the set of points of `D ∖ P` in neither of the two components, is open, because a
  component of an open subset of the plane is open and two components are equal or disjoint
  (`isOpen_notMem_two_components`);
* `U`, the union of the two components with every open piece of `D` whose complement of `P` is
  covered, is open and contains all of `P ∩ D`;
* `U` and `T` are disjoint, cover `D`, and `U` meets `D`; so `T = ∅` because `D` is connected.

That is `covered_by_two_of_local`, and it is where "at most two" really comes from. The arc, the
polygonality and the endpoint hypotheses enter only through the collar.

## The collar is a hypothesis: `Schoenflies/Strip.lean` is stated for a closed curve

The local input the argument needs is blueprint Lemma 1.8 (b) — a two-sided collar of a compact
subarc of `P ∖ ∂P`. `Schoenflies/Strip.lean`, `Schoenflies/StripLocal.lean` and
`Schoenflies/Compose.lean` build the collar of a `ClosedPolygon`, a *closed* curve, and the note
at the end of `StripLocal.lean` says in as many words that the arc case "is not formalised".
There is no way to get it from the closed case: the two tracks of a closed collar are connected
because they run all the way round the curve, and intersecting them with `D` destroys exactly
that.

So `HasArcCollars D P` is an explicit hypothesis of every theorem below. It is blueprint
Lemma 1.8 (b) with the prescribed open set taken to be `D`, together with the "local sides"
clause of that lemma in the form `StripLocal.lean` already proves in the closed case
(`StripData.carrier_subset_closure_sideL`): every point of the subarc is in the closure of both
tracks. `ArcCollar` is the bundled datum, so a discharger returns a construction rather than an
existential.

## Blueprint

* `Schoenflies.ArcCollar`, `Schoenflies.HasArcCollars` — Lemma 1.8 (b) (two-sided polygonal
  strips, the arc case) as an interface: the collar of one compact subarc as data, and the
  hypothesis that every compact subarc has one.
* `Schoenflies.isOpen_notMem_two_components`, `Schoenflies.covered_by_two_of_local` — the clopen
  step, which is the whole of the lemma once the collar is available.
* `Schoenflies.crosscut_at_most_two` — Lemma "At most two sides".
* `Schoenflies.crosscut_components_exhaust` — the same, applied to two components already known
  to be distinct; this is the form Theorem "Crosscut theorem" cites.
* `Schoenflies.Plane.mem_segment_iff_coord`, `Schoenflies.hasArcCollars_segment` — Lemma 1.8 (b)
  for a straight crosscut, which is the blueprint's edge block and nothing else. With it,
  `Schoenflies.segment_crosscut_at_most_two` is Lemma "At most two sides" for a straight
  crosscut with no hypothesis left standing, and certifies that `HasArcCollars` is satisfiable.
-/

open Metric Set unitInterval

namespace Schoenflies

variable {D P K K' : Set Plane}

/-! ### The collar of a compact subarc, as data

Blueprint Lemma 1.8 (b). `nbhd` is the neighbourhood `N`, `left` and `right` are the two tracks
`N_L, N_R`. The prescribed open set of the blueprint is `D`, which is all this development ever
prescribes.

Two clauses of the blueprint are dropped because nothing here uses them: that the tracks are
open and that they are disjoint. Two are kept and are essential: that each track is *connected*
— that is the whole point of a collar, and it is what ties the local picture at one point of the
arc to the local picture at another — and that every point of the subarc is in the closure of
both tracks, which is the blueprint's "the two sets `N_L, N_R` are the two local sides of the
curve" in the form `StripLocal.lean` proves it for a closed polygon. -/

/-- A **two-sided collar** of the compact subarc `K` of `P`, inside the region `D`: an open
neighbourhood `nbhd` of `K` contained in `D`, whose complement of `P` splits into two connected
tracks, each of which approaches every point of `K`.

Note that the splitting clause is stated for `nbhd ∖ P` and not for `nbhd ∖ K`: an open
neighbourhood of `K` necessarily contains points of `P` beyond the ends of `K`, and it is the
*whole* of `P` that has to be removed for the tracks to lie in `D ∖ P`. That is how the
blueprint states it too. -/
structure ArcCollar (D P K : Set Plane) where
  /-- the neighbourhood `N` of the subarc -/
  nbhd : Set Plane
  /-- the left track `N_L` -/
  left : Set Plane
  /-- the right track `N_R` -/
  right : Set Plane
  isOpen_nbhd : IsOpen nbhd
  subset_nbhd : K ⊆ nbhd
  nbhd_subset : nbhd ⊆ D
  nbhd_diff : nbhd \ P = left ∪ right
  isConnected_left : IsConnected left
  isConnected_right : IsConnected right
  subset_closure_left : K ⊆ closure left
  subset_closure_right : K ⊆ closure right

/-- **Blueprint Lemma 1.8 (b) as a hypothesis.** Every nondegenerate compact connected piece of
`P` lying inside `D` has a two-sided collar inside `D`.

A compact connected subset of an arc is a compact subarc, so this is the blueprint's "if `P` is
an arc and `K` is a compact subarc of `P ∖ ∂P`" — the condition `K ⊆ D ∩ P` is what "`K` avoids
the endpoints" amounts to here, since the endpoints of a crosscut are outside `D`.

Nondegeneracy is asked for because the blueprint's proof builds the collar out of edge blocks
and vertex disks along `K`, which needs `K` to contain an edge; a consumer that has a genuine
subarc always has it. -/
def HasArcCollars (D P : Set Plane) : Prop :=
  ∀ K : Set Plane, K ⊆ D ∩ P → IsCompact K → IsPreconnected K → K.Nontrivial →
    Nonempty (ArcCollar D P K)

namespace ArcCollar

theorem left_subset_nbhd_diff (C : ArcCollar D P K) : C.left ⊆ C.nbhd \ P := by
  rw [C.nbhd_diff]; exact subset_union_left

theorem right_subset_nbhd_diff (C : ArcCollar D P K) : C.right ⊆ C.nbhd \ P := by
  rw [C.nbhd_diff]; exact subset_union_right

theorem nbhd_diff_subset_diff (C : ArcCollar D P K) : C.nbhd \ P ⊆ D \ P :=
  fun _ hy => ⟨C.nbhd_subset hy.1, hy.2⟩

theorem left_subset_diff (C : ArcCollar D P K) : C.left ⊆ D \ P :=
  C.left_subset_nbhd_diff.trans C.nbhd_diff_subset_diff

theorem right_subset_diff (C : ArcCollar D P K) : C.right ⊆ D \ P :=
  C.right_subset_nbhd_diff.trans C.nbhd_diff_subset_diff

/-- The reference point on the left of the arc. Exported as a function of the collar rather
than produced by an existential, so that a consumer holding a collar holds the point. -/
noncomputable def ptL (C : ArcCollar D P K) : Plane := C.isConnected_left.nonempty.some

/-- The reference point on the right of the arc. -/
noncomputable def ptR (C : ArcCollar D P K) : Plane := C.isConnected_right.nonempty.some

theorem ptL_mem (C : ArcCollar D P K) : C.ptL ∈ C.left := C.isConnected_left.nonempty.some_mem

theorem ptR_mem (C : ArcCollar D P K) : C.ptR ∈ C.right := C.isConnected_right.nonempty.some_mem

theorem ptL_mem_diff (C : ArcCollar D P K) : C.ptL ∈ D \ P := C.left_subset_diff C.ptL_mem

theorem ptR_mem_diff (C : ArcCollar D P K) : C.ptR ∈ D \ P := C.right_subset_diff C.ptR_mem

/-- A connected piece of `D ∖ P` that meets the neighbourhood of a collar lies in one of the
two components that collar's reference points name.

The piece meets `nbhd` in a point off `P`, which is therefore in one of the two tracks; the
piece and that track together are connected inside `D ∖ P` and contain the corresponding
reference point. -/
theorem meeting_subset_components (C₀ : ArcCollar D P K') {S : Set Plane}
    (hS : IsPreconnected S) (hSsub : S ⊆ D \ P) (hmeet : (C₀.nbhd ∩ S).Nonempty) :
    S ⊆ connectedComponentIn (D \ P) C₀.ptL ∪ connectedComponentIn (D \ P) C₀.ptR := by
  obtain ⟨y, hy₀, hyS⟩ := hmeet
  have hy : y ∈ C₀.left ∪ C₀.right := by
    rw [← C₀.nbhd_diff]; exact ⟨hy₀, (hSsub hyS).2⟩
  rcases hy with hy | hy
  · refine subset_union_of_subset_left ?_ _
    have hconn : IsPreconnected (S ∪ C₀.left) :=
      IsPreconnected.union y hyS hy hS C₀.isConnected_left.2
    have hsub : S ∪ C₀.left ⊆ D \ P := union_subset hSsub C₀.left_subset_diff
    exact fun _ hz =>
      hconn.subset_connectedComponentIn (Or.inr C₀.ptL_mem) hsub (Or.inl hz)
  · refine subset_union_of_subset_right ?_ _
    have hconn : IsPreconnected (S ∪ C₀.right) :=
      IsPreconnected.union y hyS hy hS C₀.isConnected_right.2
    have hsub : S ∪ C₀.right ⊆ D \ P := union_subset hSsub C₀.right_subset_diff
    exact fun _ hz =>
      hconn.subset_connectedComponentIn (Or.inr C₀.ptR_mem) hsub (Or.inl hz)

/-- **The whole of a second collar is covered by the two components named by the first**, as
soon as the two subarcs share a point.

Both tracks of `C` approach the shared point `z`, and `C₀.nbhd` is an open neighbourhood of it,
so each track of `C` meets `C₀.nbhd`; `meeting_subset_components` then places each of them in
one of the two components. This is the blueprint's "one track meets `B_L` and the other meets
`B_R`", with the two half-disks replaced by the fixed collar. -/
theorem nbhd_diff_subset_components (C₀ : ArcCollar D P K') (C : ArcCollar D P K)
    {z : Plane} (hz' : z ∈ K') (hz : z ∈ K) :
    C.nbhd \ P ⊆ connectedComponentIn (D \ P) C₀.ptL ∪ connectedComponentIn (D \ P) C₀.ptR := by
  have hmeetL : (C₀.nbhd ∩ C.left).Nonempty :=
    mem_closure_iff.1 (C.subset_closure_left hz) C₀.nbhd C₀.isOpen_nbhd (C₀.subset_nbhd hz')
  have hmeetR : (C₀.nbhd ∩ C.right).Nonempty :=
    mem_closure_iff.1 (C.subset_closure_right hz) C₀.nbhd C₀.isOpen_nbhd (C₀.subset_nbhd hz')
  rw [C.nbhd_diff]
  exact union_subset
    (C₀.meeting_subset_components C.isConnected_left.2 C.left_subset_diff hmeetL)
    (C₀.meeting_subset_components C.isConnected_right.2 C.right_subset_diff hmeetR)

end ArcCollar

/-! ### The clopen step -/

/-- The points of an open set that are in neither of two prescribed components form an open
set: each such point drags its whole component with it, and a component of an open subset of
the plane is open. -/
theorem isOpen_notMem_two_components {S : Set Plane} (hS : IsOpen S) (zL zR : Plane) :
    IsOpen {y | y ∈ S ∧ y ∉ connectedComponentIn S zL ∧ y ∉ connectedComponentIn S zR} := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨hyS, hyL, hyR⟩
  refine ⟨connectedComponentIn S y, ?_, Plane.isOpen_connectedComponentIn hS,
    mem_connectedComponentIn hyS⟩
  intro w hw
  -- Two components are equal or disjoint: if `w` were in one of the two named components, that
  -- component would *be* the component of `y`, and `y` would be in it.
  have hcw : connectedComponentIn S y = connectedComponentIn S w := connectedComponentIn_eq hw
  refine ⟨connectedComponentIn_subset S y hw, fun hwL => hyL ?_, fun hwR => hyR ?_⟩
  · rw [show connectedComponentIn S zL = connectedComponentIn S y from
      (connectedComponentIn_eq hwL).trans hcw.symm]
    exact mem_connectedComponentIn hyS
  · rw [show connectedComponentIn S zR = connectedComponentIn S y from
      (connectedComponentIn_eq hwR).trans hcw.symm]
    exact mem_connectedComponentIn hyS

/-- **The clopen step, and the whole of "at most two sides" once a collar is available.** If
every point of `P` inside the region `D` has a neighbourhood inside `D` whose complement of `P`
is covered by the components of two fixed points `z_L, z_R`, then all of `D ∖ P` is covered by
those two components.

The set `T` of points of `D ∖ P` in neither component is open; the union `U` of the two
components with all the good neighbourhoods is open, contains `P ∩ D` and meets `D`; the two
are disjoint and cover `D`. Connectedness of `D` kills `T`. -/
theorem covered_by_two_of_local (hDopen : IsOpen D) (hDconn : IsPreconnected D)
    (hPclosed : IsClosed P) {zL zR : Plane} (hzL : zL ∈ D \ P)
    (hloc : ∀ w ∈ D ∩ P, ∃ V : Set Plane, IsOpen V ∧ w ∈ V ∧ V ⊆ D ∧
      V \ P ⊆ connectedComponentIn (D \ P) zL ∪ connectedComponentIn (D \ P) zR)
    {x : Plane} (hx : x ∈ D \ P) :
    x ∈ connectedComponentIn (D \ P) zL ∨ x ∈ connectedComponentIn (D \ P) zR := by
  by_contra hcon
  push Not at hcon
  have hSopen : IsOpen (D \ P) := hDopen.sdiff hPclosed
  -- `W` gathers every open piece of `D` that the hypothesis certifies.
  have hWopen : IsOpen (⋃₀ {V : Set Plane | IsOpen V ∧ V ⊆ D ∧
      V \ P ⊆ connectedComponentIn (D \ P) zL ∪ connectedComponentIn (D \ P) zR}) :=
    isOpen_sUnion fun _ hV => hV.1
  have hUopen : IsOpen (connectedComponentIn (D \ P) zL ∪ connectedComponentIn (D \ P) zR ∪
      ⋃₀ {V : Set Plane | IsOpen V ∧ V ⊆ D ∧
        V \ P ⊆ connectedComponentIn (D \ P) zL ∪ connectedComponentIn (D \ P) zR}) :=
    ((Plane.isOpen_connectedComponentIn hSopen).union
      (Plane.isOpen_connectedComponentIn hSopen)).union hWopen
  have hTopen := isOpen_notMem_two_components hSopen zL zR
  -- `U` and `T` are disjoint: a point of `T` is off `P`, so if it were in `W` it would be in
  -- one of the two components, and it is in neither by definition.
  have hdisj : ∀ y, y ∈ connectedComponentIn (D \ P) zL ∪ connectedComponentIn (D \ P) zR ∪
      ⋃₀ {V : Set Plane | IsOpen V ∧ V ⊆ D ∧
        V \ P ⊆ connectedComponentIn (D \ P) zL ∪ connectedComponentIn (D \ P) zR} →
      y ∈ {y | y ∈ D \ P ∧ y ∉ connectedComponentIn (D \ P) zL ∧
        y ∉ connectedComponentIn (D \ P) zR} → False := by
    rintro y (hy | hy) ⟨hyS, hyL, hyR⟩
    · exact hy.elim hyL hyR
    · obtain ⟨V, hV, hyV⟩ := hy
      exact (hV.2.2 ⟨hyV, hyS.2⟩).elim hyL hyR
  -- and they cover `D`: a point of `D` on `P` is inside one of the certified pieces.
  have hcover : D ⊆ (connectedComponentIn (D \ P) zL ∪ connectedComponentIn (D \ P) zR ∪
      ⋃₀ {V : Set Plane | IsOpen V ∧ V ⊆ D ∧
        V \ P ⊆ connectedComponentIn (D \ P) zL ∪ connectedComponentIn (D \ P) zR}) ∪
      {y | y ∈ D \ P ∧ y ∉ connectedComponentIn (D \ P) zL ∧
        y ∉ connectedComponentIn (D \ P) zR} := by
    intro y hyD
    by_cases hyP : y ∈ P
    · obtain ⟨V, hVopen, hyV, hVD, hVsub⟩ := hloc y ⟨hyD, hyP⟩
      exact Or.inl (Or.inr ⟨V, ⟨hVopen, hVD, hVsub⟩, hyV⟩)
    · by_cases hyL : y ∈ connectedComponentIn (D \ P) zL
      · exact Or.inl (Or.inl (Or.inl hyL))
      by_cases hyR : y ∈ connectedComponentIn (D \ P) zR
      · exact Or.inl (Or.inl (Or.inr hyR))
      exact Or.inr ⟨⟨hyD, hyP⟩, hyL, hyR⟩
  obtain ⟨y, hyD, hyU, hyT⟩ := hDconn _ _ hUopen hTopen hcover
    ⟨zL, hzL.1, Or.inl (Or.inl (mem_connectedComponentIn hzL))⟩
    ⟨x, hx.1, hx, hcon.1, hcon.2⟩
  exact hdisj y hyU hyT

/-! ### Lemma "At most two sides" -/

/-- **Lemma "At most two sides".** Let `D` be a region and `P` a simple polygonal arc whose
endpoints `a, b` lie outside `D` and whose remaining points lie in `D`. Then there are two
points `z_L, z_R` of `D ∖ P` such that every point of `D ∖ P` lies in the component of one of
them — that is, `D ∖ P` has at most two components.

`IsPolygonal P` is carried because the blueprint statement carries it, and because it is what
makes `HasArcCollars` discharge­able; this proof does not use it, since all the geometry is
inside the collar.

The reference points are the two reference points of the collar of the middle third of the arc:
`K₀ = f '' [1/4, 3/4]` for a parametrisation `f` of `P`. Any other nondegenerate compact subarc
would do, and `ArcCollar.nbhd_diff_subset_components` is stated so that a consumer that has a
collar of its own can use *its* reference points instead. -/
theorem crosscut_at_most_two {a b : Plane}
    (hDopen : IsOpen D) (hDconn : IsPreconnected D)
    (hP : IsArcBetween P a b) (_hPpoly : IsPolygonal P)
    (ha : a ∉ D) (hb : b ∉ D) (hPD : P \ {a, b} ⊆ D)
    (hcollars : HasArcCollars D P) :
    ∃ zL ∈ D \ P, ∃ zR ∈ D \ P, ∀ x ∈ D \ P,
      x ∈ connectedComponentIn (D \ P) zL ∨ x ∈ connectedComponentIn (D \ P) zR := by
  have hPclosed : IsClosed P := hP.isArc.isClosed
  obtain ⟨f, hc, hi, himg, h0, h1⟩ := hP
  -- The part of the arc inside the region is exactly its interior, because its two endpoints
  -- are outside `D` and everything else is inside.
  have hDPeq : D ∩ P = f '' Ioo 0 1 := by
    have hdiff : P \ {a, b} = f '' Ioo 0 1 := by
      rw [← himg, ← h0, ← h1, ← openArc_eq_diff hi]
      rfl
    rw [← hdiff]
    ext y
    simp only [mem_inter_iff, mem_sdiff, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨hyD, hyP⟩ => ⟨hyP, ?_⟩, fun ⟨hyP, hy⟩ => ⟨hPD ⟨hyP, by simpa using hy⟩, hyP⟩⟩
    rintro (rfl | rfl)
    exacts [ha hyD, hb hyD]
  -- Every nondegenerate closed parameter interval inside `(0, 1)` names an admissible subarc.
  have hsubarc : ∀ s t : ℝ, 0 < s → s < t → t < 1 → Nonempty (ArcCollar D P (f '' Icc s t)) := by
    intro s t hs hst ht
    have hsubI : Icc s t ⊆ I := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hsubIoo : Icc s t ⊆ Ioo 0 1 := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hsI : s ∈ Icc s t := left_mem_Icc.2 hst.le
    have htI : t ∈ Icc s t := right_mem_Icc.2 hst.le
    refine hcollars _ (by rw [hDPeq]; exact image_mono hsubIoo)
      (isCompact_image_of_subset_I hc hsubI isClosed_Icc)
      (isPreconnected_Icc.image f (hc.mono hsubI))
      ⟨f s, mem_image_of_mem f hsI, f t, mem_image_of_mem f htI, fun h => ?_⟩
    exact absurd (hi (hsubI hsI) (hsubI htI) h) (ne_of_lt hst)
  -- The fixed collar, around the middle half of the arc.
  obtain ⟨C₀⟩ := hsubarc (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hz₀ : f (1 / 2) ∈ f '' Icc (1 / 4 : ℝ) (3 / 4) :=
    mem_image_of_mem f ⟨by norm_num, by norm_num⟩
  refine ⟨C₀.ptL, C₀.ptL_mem_diff, C₀.ptR, C₀.ptR_mem_diff, fun x hx => ?_⟩
  refine covered_by_two_of_local hDopen hDconn hPclosed C₀.ptL_mem_diff (fun w hw => ?_) hx
  -- For a point `w` of the arc inside `D`, take the subarc that joins it to the middle half:
  -- its collar is a neighbourhood of `w` and shares the point `f (1/2)` with the fixed one.
  rw [hDPeq] at hw
  obtain ⟨u, hu, rfl⟩ := hw
  obtain ⟨C⟩ := hsubarc (min u (1 / 4)) (max u (3 / 4))
    (lt_min hu.1 (by norm_num)) (by have := min_le_right u (1 / 4 : ℝ)
                                    have := le_max_right u (3 / 4 : ℝ)
                                    linarith)
    (max_lt hu.2 (by norm_num))
  refine ⟨C.nbhd, C.isOpen_nbhd,
    C.subset_nbhd (mem_image_of_mem f ⟨min_le_left _ _, le_max_left _ _⟩), C.nbhd_subset, ?_⟩
  exact C₀.nbhd_diff_subset_components C hz₀
    (mem_image_of_mem f ⟨le_trans (min_le_right _ _) (by norm_num),
      le_trans (by norm_num) (le_max_right _ _)⟩)

/-- **"At most two", read off two components already known to be distinct.** This is the form
Theorem "Crosscut theorem" cites: the crosscut-cells lemma hands it two *distinct* components of
`D ∖ P`, and this says there is nothing else.

Stated for an arbitrary set `S`, since it is pure component bookkeeping: if everything is
covered by the components of `z_L, z_R` and `v₁, v₂` have different components, then those two
components are the two, in one order or the other. -/
theorem covered_by_two_components_of_ne {S : Set Plane} {zL zR v₁ v₂ : Plane}
    (h : ∀ x ∈ S, x ∈ connectedComponentIn S zL ∨ x ∈ connectedComponentIn S zR)
    (h₁ : v₁ ∈ S) (h₂ : v₂ ∈ S)
    (hne : connectedComponentIn S v₁ ≠ connectedComponentIn S v₂) :
    ∀ x ∈ S, x ∈ connectedComponentIn S v₁ ∨ x ∈ connectedComponentIn S v₂ := by
  intro x hx
  rcases h v₁ h₁ with hv₁ | hv₁ <;> rcases h v₂ h₂ with hv₂ | hv₂
  · exact absurd ((connectedComponentIn_eq hv₁).symm.trans (connectedComponentIn_eq hv₂)) hne
  · rcases h x hx with hxx | hxx
    · exact Or.inl (by rw [connectedComponentIn_eq hv₁] at hxx; exact hxx)
    · exact Or.inr (by rw [connectedComponentIn_eq hv₂] at hxx; exact hxx)
  · rcases h x hx with hxx | hxx
    · exact Or.inr (by rw [connectedComponentIn_eq hv₂] at hxx; exact hxx)
    · exact Or.inl (by rw [connectedComponentIn_eq hv₁] at hxx; exact hxx)
  · exact absurd ((connectedComponentIn_eq hv₁).symm.trans (connectedComponentIn_eq hv₂)) hne

/-! ### The collar hypothesis is not vacuous: a straight crosscut

The collar of a *straight* crosscut is a rectangle, and the free-standing frame toolkit of
`Schoenflies/Strip.lean` — `coordAlong`, `coordAcross`, `strip`, `isOpen_strip`, `convex_strip`,
`dist_foot`, `frame_decomp` — builds it directly, with no cyclic vertex family in sight. So
`HasArcCollars` is discharged outright in the simplest crosscut configuration, and
`segment_crosscut_at_most_two` below is a hypothesis-free instance of the lemma.

This is the shape a general discharger has to reproduce along a chain of edges: it is exactly
the blueprint's edge block, and what is missing is the vertex disks between consecutive blocks
and the end cross-sections. -/

namespace Plane

/-- A nondegenerate segment has a unit direction and a length: `L • u = b - a` with `‖u‖ = 1`.

Stated as an existential so that the direction and the length are *opaque* to the consumer.
Writing them as `dir (b - a)` and `‖b - a‖` makes every subsequent rewrite of `b` reach inside
them, which is exactly the friction the strip apparatus avoids by carrying `tang` and `len` as
fields. -/
theorem exists_direction_length {a b : Plane} (hab : a ≠ b) :
    ∃ (u : Plane) (L : ℝ), 0 < L ∧ IsDirection u ∧ L • u = b - a := by
  have hne : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have hL : (0 : ℝ) < ‖b - a‖ := norm_pos_iff.2 hne
  exact ⟨dir (b - a), ‖b - a‖, hL, isDirection_dir hne, by
    rw [dir, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]⟩

/-- **A nondegenerate segment, read in the frame of its own direction.** Its points are the ones
at signed distance zero whose progress along the direction lies between `0` and the length.

This is the segment analogue of `ClosedPolygon.mem_edge_iff`, which is stated for an edge of a
closed polygon and so is unavailable for a lone segment. -/
theorem mem_segment_iff_coord {a b u x : Plane} {L : ℝ} (hL : 0 < L) (hu : IsDirection u)
    (hLu : L • u = b - a) :
    x ∈ segment ℝ a b ↔ coordAcross a u x = 0 ∧ coordAlong a u x ∈ Icc 0 L := by
  constructor
  · intro hx
    rw [segment_eq_image'] at hx
    obtain ⟨θ, hθ, rfl⟩ := hx
    have hrw : a + θ • (b - a) = a + (θ * L) • u + (0 : ℝ) • perp u := by
      rw [mul_smul, hLu]; module
    dsimp only
    rw [hrw, coordAlong_param hu, coordAcross_param hu]
    exact ⟨rfl, mul_nonneg hθ.1 hL.le, by nlinarith [hθ.2, hL.le]⟩
  · rintro ⟨h0, hc⟩
    rw [segment_eq_image']
    refine ⟨coordAlong a u x / L, ⟨div_nonneg hc.1 hL.le, (div_le_one hL).2 hc.2⟩, ?_⟩
    dsimp only
    rw [← hLu, smul_smul, div_mul_cancel₀ _ hL.ne']
    nth_rewrite 2 [frame_decomp hu a x]
    rw [h0]
    module

/-- A point at signed distance zero is the point of the line with its own progress. -/
theorem eq_foot_of_coordAcross_eq_zero {a u x : Plane} (hu : IsDirection u)
    (h0 : coordAcross a u x = 0) : x = a + (coordAlong a u x) • u := by
  nth_rewrite 1 [frame_decomp hu a x]
  rw [h0]
  module

end Plane

open Plane in
/-- **A straight crosscut has two-sided collars.** For a nondegenerate segment whose endpoints
lie outside the region and whose remaining points lie inside, blueprint Lemma 1.8 (b) is a
rectangle: an open block around the subarc, of half-width small enough to stay inside the
region, split by the line of the segment into two convex halves.

This discharges `HasArcCollars` in the one case the existing strip apparatus reaches without an
arc collar being built, and so certifies that the hypothesis of `crosscut_at_most_two` is
satisfiable. -/
theorem hasArcCollars_segment {a b : Plane} (hab : a ≠ b) (hDopen : IsOpen D)
    (ha : a ∉ D) (hb : b ∉ D) (hPD : segment ℝ a b \ {a, b} ⊆ D) :
    HasArcCollars D (segment ℝ a b) := by
  obtain ⟨u, L, hL, hu, hLu⟩ := exists_direction_length hab
  -- Reading the two coordinates off a frame position, and off the two endpoints.
  have hAlong : ∀ c s : ℝ, coordAlong a u (a + c • u + s • perp u) = c :=
    fun c s => coordAlong_param hu a c s
  have hAcross : ∀ c s : ℝ, coordAcross a u (a + c • u + s • perp u) = s :=
    fun c s => coordAcross_param hu a c s
  have hzero : ∀ c : ℝ, a + c • u = a + c • u + (0 : ℝ) • perp u := fun c => by module
  have hfoot : ∀ c : ℝ, coordAlong a u (a + c • u) = c := fun c => by
    rw [hzero c]; exact hAlong c 0
  have hfoot' : ∀ c : ℝ, coordAcross a u (a + c • u) = 0 := fun c => by
    rw [hzero c]; exact hAcross c 0
  have hAa : coordAlong a u a = 0 := by simp [coordAlong]
  have hAb : coordAlong a u b = L := by
    rw [coordAlong, ← hLu, real_inner_smul_right, real_inner_self_eq_norm_mul_norm, hu.norm]
    ring
  -- A point of the line strictly between the two endpoints is inside the region.
  have hline : ∀ c : ℝ, 0 < c → c < L → a + c • u ∈ D ∩ segment ℝ a b := by
    intro c hc0 hcL
    have hmem : a + c • u ∈ segment ℝ a b :=
      (mem_segment_iff_coord hL hu hLu).2 ⟨hfoot' c, by rw [hfoot c]; exact ⟨hc0.le, hcL.le⟩⟩
    refine ⟨hPD ⟨hmem, ?_⟩, hmem⟩
    simp only [mem_insert_iff, mem_singleton_iff]
    rintro (h | h)
    · have hcc := hfoot c
      rw [h, hAa] at hcc
      exact absurd hcc.symm (ne_of_gt hc0)
    · have hcc := hfoot c
      rw [h, hAb] at hcc
      exact absurd hcc.symm (ne_of_lt hcL)
  intro K hKsub hKcompact _ hKnontriv
  -- The progress of a point of `K` is strictly between `0` and `L`: at the two extremes the
  -- point would be an endpoint of the segment, and the endpoints are outside `D`.
  have hKcoord : ∀ x ∈ K, coordAcross a u x = 0 ∧ 0 < coordAlong a u x ∧ coordAlong a u x < L := by
    intro x hx
    obtain ⟨h0, hc⟩ := (mem_segment_iff_coord hL hu hLu).1 (hKsub hx).2
    refine ⟨h0, lt_of_le_of_ne hc.1 ?_, lt_of_le_of_ne hc.2 ?_⟩
    · intro hz
      have hxa : x = a := by
        have h := eq_foot_of_coordAcross_eq_zero hu h0
        rwa [← hz, zero_smul, add_zero] at h
      exact ha (hxa ▸ (hKsub hx).1)
    · intro hz
      have hxb : x = b := by
        have h := eq_foot_of_coordAcross_eq_zero hu h0
        rw [hz, hLu, show a + (b - a) = b from by module] at h
        exact h
      exact hb (hxb ▸ (hKsub hx).1)
  obtain ⟨p, hpK, hpmin⟩ :=
    hKcompact.exists_isMinOn hKnontriv.nonempty (continuous_coordAlong a u).continuousOn
  obtain ⟨q, hqK, hqmax⟩ :=
    hKcompact.exists_isMaxOn hKnontriv.nonempty (continuous_coordAlong a u).continuousOn
  have hc₁pos : 0 < coordAlong a u p := (hKcoord p hpK).2.1
  have hc₂lt : coordAlong a u q < L := (hKcoord q hqK).2.2
  have hc₁c₂ : coordAlong a u p ≤ coordAlong a u q := isMinOn_iff.1 hpmin q hqK
  set t₁ := coordAlong a u p / 2 with ht₁
  set t₂ := (coordAlong a u q + L) / 2 with ht₂
  have ht₁pos : 0 < t₁ := by rw [ht₁]; linarith
  have ht₁c₁ : t₁ < coordAlong a u p := by rw [ht₁]; linarith
  have hc₂t₂ : coordAlong a u q < t₂ := by rw [ht₂]; linarith
  have ht₂L : t₂ < L := by rw [ht₂]; linarith
  have ht₁t₂ : t₁ < t₂ := by linarith
  -- The core of the block: the closed piece of the line over `[t₁, t₂]`, compact and inside `D`.
  have hScompact : IsCompact ((fun c : ℝ => a + c • u) '' Icc t₁ t₂) :=
    isCompact_Icc.image (by fun_prop)
  have hSsub : (fun c : ℝ => a + c • u) '' Icc t₁ t₂ ⊆ D := by
    rintro _ ⟨c, hc, rfl⟩
    exact (hline c (lt_of_lt_of_le ht₁pos hc.1) (lt_of_le_of_lt hc.2 ht₂L)).1
  obtain ⟨ρ, hρ, hρD⟩ := Plane.exists_thickening_subset hScompact hDopen hSsub
  -- Both halves reach every point of `K`, by offsetting it perpendicularly.
  have hclose : ∀ x ∈ K, ∀ d : ℝ,
      dist x (a + (coordAlong a u x) • u + d • perp u) = |d| := by
    intro x hx d
    nth_rewrite 1 [eq_foot_of_coordAcross_eq_zero hu (hKcoord x hx).1]
    rw [dist_eq_norm,
      show a + (coordAlong a u x) • u -
        (a + (coordAlong a u x) • u + d • perp u) = (-d) • perp u from by module,
      norm_smul, Real.norm_eq_abs, norm_perp, hu.norm, mul_one, abs_neg]
  have hKt : ∀ x ∈ K, t₁ < coordAlong a u x ∧ coordAlong a u x < t₂ := fun x hx =>
    ⟨lt_of_lt_of_le ht₁c₁ (isMinOn_iff.1 hpmin x hx),
      lt_of_le_of_lt (isMaxOn_iff.1 hqmax x hx) hc₂t₂⟩
  refine ⟨{ nbhd := strip a u t₁ t₂ (-ρ) ρ
            left := strip a u t₁ t₂ 0 ρ
            right := strip a u t₁ t₂ (-ρ) 0
            isOpen_nbhd := isOpen_strip a u t₁ t₂ (-ρ) ρ
            subset_nbhd := ?_
            nbhd_subset := ?_
            nbhd_diff := ?_
            isConnected_left := ?_
            isConnected_right := ?_
            subset_closure_left := ?_
            subset_closure_right := ?_ }⟩
  · -- `K` is inside the block: its progress is between the two bounds and its offset is zero.
    intro x hx
    exact ⟨(hKt x hx).1, (hKt x hx).2, by rw [(hKcoord x hx).1]; linarith,
      by rw [(hKcoord x hx).1]; exact hρ⟩
  · -- The block is inside `D`: every point is within `ρ` of the foot of its perpendicular.
    intro x hx
    refine hρD (mem_thickening_iff.2 ⟨a + (coordAlong a u x) • u, ⟨_, ⟨hx.1.le, hx.2.1.le⟩, rfl⟩,
      ?_⟩)
    rw [dist_foot hu, abs_lt]
    exact ⟨hx.2.2.1, hx.2.2.2⟩
  · -- Off the segment, the block is the two open halves: a point of the block at signed distance
    -- zero is on the segment, because its progress lies inside `[0, L]`.
    ext x
    simp only [mem_sdiff, mem_union, mem_strip_iff]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
      rcases lt_trichotomy (coordAcross a u x) 0 with h | h | h
      · exact Or.inr ⟨h1, h2, h3, h⟩
      · exact absurd ((mem_segment_iff_coord hL hu hLu).2
          ⟨h, by linarith [ht₁pos], by linarith [ht₂L]⟩) h5
      · exact Or.inl ⟨h1, h2, h, h4⟩
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · refine ⟨⟨h1, h2, by linarith, h4⟩, fun hmem => ?_⟩
        linarith [((mem_segment_iff_coord hL hu hLu).1 hmem).1]
      · refine ⟨⟨h1, h2, h3, by linarith⟩, fun hmem => ?_⟩
        linarith [((mem_segment_iff_coord hL hu hLu).1 hmem).1]
  · exact (convex_strip a u t₁ t₂ 0 ρ).isConnected
      ⟨a + ((t₁ + t₂) / 2) • u + (ρ / 2) • perp u,
        (mem_strip_param hu a).2 ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  · exact (convex_strip a u t₁ t₂ (-ρ) 0).isConnected
      ⟨a + ((t₁ + t₂) / 2) • u + (-(ρ / 2)) • perp u,
        (mem_strip_param hu a).2 ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hσ : 0 < min (ρ / 2) (ε / 2) := lt_min (by linarith) (by linarith)
    refine ⟨a + (coordAlong a u x) • u + (min (ρ / 2) (ε / 2)) • perp u,
      (mem_strip_param hu a).2 ⟨(hKt x hx).1, (hKt x hx).2, hσ,
        lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩, ?_⟩
    rw [hclose x hx _, abs_of_pos hσ]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hσ : 0 < min (ρ / 2) (ε / 2) := lt_min (by linarith) (by linarith)
    refine ⟨a + (coordAlong a u x) • u + (-(min (ρ / 2) (ε / 2))) • perp u,
      (mem_strip_param hu a).2 ⟨(hKt x hx).1, (hKt x hx).2,
        by have := min_le_left (ρ / 2) (ε / 2); linarith, neg_neg_iff_pos.2 hσ⟩, ?_⟩
    rw [hclose x hx _, abs_neg, abs_of_pos hσ]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

/-- **A straight crosscut cuts a region into at most two pieces**, with no hypothesis left
standing: `hasArcCollars_segment` discharges the collar. -/
theorem segment_crosscut_at_most_two {a b : Plane} (hab : a ≠ b)
    (hDopen : IsOpen D) (hDconn : IsPreconnected D) (ha : a ∉ D) (hb : b ∉ D)
    (hPD : segment ℝ a b \ {a, b} ⊆ D) :
    ∃ zL ∈ D \ segment ℝ a b, ∃ zR ∈ D \ segment ℝ a b, ∀ x ∈ D \ segment ℝ a b,
      x ∈ connectedComponentIn (D \ segment ℝ a b) zL ∨
        x ∈ connectedComponentIn (D \ segment ℝ a b) zR :=
  crosscut_at_most_two hDopen hDconn (isArcBetween_segment hab) (isPolygonal_segment a b) ha hb
    hPD (hasArcCollars_segment hab hDopen ha hb hPD)

/-- **Lemma "At most two sides", in the form the crosscut theorem consumes.** Two distinct
components of `D ∖ P` exhaust it. -/
theorem crosscut_components_exhaust {a b v₁ v₂ : Plane}
    (hDopen : IsOpen D) (hDconn : IsPreconnected D)
    (hP : IsArcBetween P a b) (hPpoly : IsPolygonal P)
    (ha : a ∉ D) (hb : b ∉ D) (hPD : P \ {a, b} ⊆ D)
    (hcollars : HasArcCollars D P)
    (h₁ : v₁ ∈ D \ P) (h₂ : v₂ ∈ D \ P)
    (hne : connectedComponentIn (D \ P) v₁ ≠ connectedComponentIn (D \ P) v₂) :
    ∀ x ∈ D \ P, x ∈ connectedComponentIn (D \ P) v₁ ∨ x ∈ connectedComponentIn (D \ P) v₂ := by
  obtain ⟨zL, -, zR, -, hcov⟩ :=
    crosscut_at_most_two hDopen hDconn hP hPpoly ha hb hPD hcollars
  exact covered_by_two_components_of_ne hcov h₁ h₂ hne

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/CrosscutAtMostTwo.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/GeneralCrosscut.lean ======
section


/-!
# The crosscut theorem for a general Jordan curve

`P` is a simple polygonal arc with distinct endpoints `p, q` on a Jordan curve `C` and all its
remaining points in `D = Int(C)`; `A₁, A₂` are the two arcs of `C` from `p` to `q`. Then
`D ∖ P` has exactly two components, namely `Int(A₁ ∪ P)` and `Int(A₂ ∪ P)`, and consequently
`ℝ² ∖ (C ∪ P)` has precisely three regions, with boundaries `C`, `A₁ ∪ P`, `A₂ ∪ P`.

The proof is short because both halves already exist. `Schoenflies.crosscut_cells` exhibits two
distinct components of `D ∖ P`; `Schoenflies.crosscut_components_exhaust` says there are no
others; and the final paragraph is `Schoenflies.Plane.connectedComponentIn_eq_of_frontier_disjoint`
applied three times. All this module does is fit the pieces together and name the result.

## The two sides are named by their arcs, and they are `inside (Aᵢ ∪ P)`

Everything Part II asks of this theorem is asked of *one labelled side*:
`lem:crosscut-side-correspondence` wants "the component whose closure meets `C` in `Aᵢ`" as a
function of `i`, and `prop:initial-pair`, `lem:cellulation-invariants` and `thm:finite-transfer`
all consume the labelled form. So there is no existential anywhere in the conclusions below: the
side belonging to the arc `A` is literally `Schoenflies.inside (A ∪ P)`, which is already a
function of `A`, carries the whole `inside`/`IsSeparating` API, and is exactly the set the
blueprint writes `Int(A ∪ P)`. The labelling lemma is `IsCrosscut.closure_side_inter`:

    closure (inside (A₁ ∪ P)) ∩ C = A₁.

Each statement is proved for `A₁` only; `IsCutPair.symm` swaps the two arcs, so
`h.foo hjordan hcut.symm` is the `A₂` instance of `h.foo hjordan hcut`. That is why no lemma
below mentions `A₂` in its conclusion.

## What is assumed

Two hypotheses are threaded through, both of which are being discharged elsewhere right now:

* `hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S` — `thm:jordan`. Only the
  separation clause is used; the boundary clause is part of `Schoenflies.IsSeparating`, so no
  second hypothesis is needed.
* `hcollars : HasArcCollars (inside C) P` — blueprint Lemma 1.8 (b) for the arc `P` inside the
  Jordan domain, the standing hypothesis of `Schoenflies/CrosscutAtMostTwo.lean`.

Neither is a restatement of anything proved here.

## Blueprint

* `Schoenflies.IsCrosscut` — the hypotheses of `thm:general-crosscut` on `C, P, p, q`.
* `Schoenflies.IsCutPair` — "`A₁, A₂` the two arcs of `C` from `p` to `q`, as in
  `lem:jordan-circle`"; `Schoenflies.exists_isCutPair` produces one from
  `IsJordanCurve.two_arcs`.
* `Schoenflies.IsCrosscut.side_subset`, `.side_isComponent`, `.closure_side_inter`,
  `.side_ne`, `.disjoint_sides`, `.components_eq`, `.inside_diff_eq` — the first half of
  `thm:general-crosscut`, one labelled side at a time, and then the exhaustion. The side's own
  topology comes with it: `.isOpen_side`, `.isConnected_side`, `.isBounded_side`,
  `.side_nonempty`, `.frontier_side`, `.closure_side`.
* `Schoenflies.general_crosscut` — `thm:general-crosscut`, first sentence, bundled.
* `Schoenflies.IsCrosscut.compl_eq`, `.compl_eq_three`, `.outside_isComponent`,
  `.side_isComponent_compl`, `.three_regions` — the "consequently" sentence.
* `Schoenflies.general_crosscut_three_regions` — `thm:general-crosscut`, second sentence,
  bundled, with the three boundaries.
* `Schoenflies.IsArcBetween.not_subset_pair` — an arc is more than its two endpoints; general,
  and the only new fact about arcs this module needs.
-/

open Bornology Set unitInterval

namespace Schoenflies

variable {C P A A₁ A₂ : Set Plane} {p q z : Plane}

/-! ### An arc is more than its two endpoints

This is what `Schoenflies.arcs_ne` needs in order to conclude `A₁ ≠ A₂` from the fact that the
two arcs meet only at `p` and `q`. It is a general fact about arcs and belongs in
`Schoenflies/Curve.lean`; it is here because nothing on `main` states it. -/

/-- An arc between two points is not just those two points: the midpoint parameter carries a
third point of it, because the parametrisation is injective. -/
theorem IsArcBetween.not_subset_pair (h : IsArcBetween A p q) : ¬ A ⊆ ({p, q} : Set Plane) := by
  obtain ⟨f, -, hi, rfl, rfl, rfl⟩ := h
  intro hsub
  have hhalf : (1 / 2 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have hmem := hsub (mem_image_of_mem f hhalf)
  simp only [mem_insert_iff, mem_singleton_iff] at hmem
  rcases hmem with h' | h'
  · exact absurd (hi hhalf zero_mem_I h') (by norm_num)
  · exact absurd (hi hhalf one_mem_I h') (by norm_num)

/-! ### The configuration

Two bundles of hypotheses. `IsCrosscut C P p q` is the blueprint's "`P` is a simple polygonal
arc with distinct endpoints `p, q ∈ C` and all other points in `D = Int(C)`"; distinctness of
`p` and `q` is *not* a field, since an arc between two points always has them distinct.
`IsCutPair C p q A₁ A₂` is "`A₁, A₂` are the two arcs of `C` from `p` to `q`". The two are kept
apart because the arcs are a *choice* — swapping them is a symmetry of the whole theorem, and
`IsCutPair.symm` is what makes every statement below need proving only once. -/

/-- **The crosscut configuration.** A Jordan curve `C` and a simple polygonal arc `P` from
`p ∈ C` to `q ∈ C` whose remaining points all lie in the Jordan domain `inside C`. -/
structure IsCrosscut (C P : Set Plane) (p q : Plane) : Prop where
  /-- `C` is a Jordan curve. -/
  curve : IsJordanCurve C
  /-- `P` is a simple arc from `p` to `q`. -/
  arc : IsArcBetween P p q
  /-- `P` is polygonal. -/
  polygonal : IsPolygonal P
  /-- The first endpoint is on the curve. -/
  left_mem : p ∈ C
  /-- The second endpoint is on the curve. -/
  right_mem : q ∈ C
  /-- Every other point of the crosscut is inside the curve. -/
  sdiff_subset : P \ {p, q} ⊆ inside C

/-- **The two arcs of `C` from `p` to `q`**, as in `lem:jordan-circle`: two arcs between the
same two points which cover the curve and meet in exactly those two points. -/
structure IsCutPair (C : Set Plane) (p q : Plane) (A₁ A₂ : Set Plane) : Prop where
  /-- The first piece is an arc from `p` to `q`. -/
  fst : IsArcBetween A₁ p q
  /-- The second piece is an arc from `p` to `q`. -/
  snd : IsArcBetween A₂ p q
  /-- The two pieces cover the curve. -/
  union_eq : A₁ ∪ A₂ = C
  /-- The two pieces meet exactly at the two cut points. -/
  inter_eq : A₁ ∩ A₂ = {p, q}

namespace IsCutPair

/-- Swapping the two arcs. Every conclusion of this module is proved for `A₁` and obtained for
`A₂` by composing with this. -/
theorem symm (h : IsCutPair C p q A₁ A₂) : IsCutPair C p q A₂ A₁ :=
  ⟨h.snd, h.fst, by rw [union_comm]; exact h.union_eq, by rw [inter_comm]; exact h.inter_eq⟩

theorem fst_subset (h : IsCutPair C p q A₁ A₂) : A₁ ⊆ C := by
  rw [← h.union_eq]; exact subset_union_left

theorem snd_subset (h : IsCutPair C p q A₁ A₂) : A₂ ⊆ C := h.symm.fst_subset

/-- The two arcs are distinct: they meet only at `p` and `q`, and neither is just `{p, q}`. -/
theorem ne (h : IsCutPair C p q A₁ A₂) : A₁ ≠ A₂ :=
  arcs_ne h.inter_eq.subset h.fst.not_subset_pair

end IsCutPair

/-- Two distinct points of a Jordan curve cut it into a pair of arcs. This is
`IsJordanCurve.two_arcs`, repackaged. -/
theorem exists_isCutPair (hC : IsJordanCurve C) (hp : p ∈ C) (hq : q ∈ C) (hpq : p ≠ q) :
    ∃ A₁ A₂, IsCutPair C p q A₁ A₂ := by
  obtain ⟨A, B, hA, hB, hcov, hmeet⟩ := hC.two_arcs hp hq hpq
  exact ⟨A, B, hA, hB, hcov, hmeet⟩

/-! ### Elementary consequences of the configuration

Nothing here needs `thm:jordan`: these are the set-theoretic facts that turn "the crosscut runs
inside the curve" into the hypotheses `Schoenflies.crosscut_cells` takes. -/

namespace IsCrosscut

theorem left_notMem_inside (h : IsCrosscut C P p q) : p ∉ inside C := fun hp =>
  inside_subset_compl hp h.left_mem

theorem right_notMem_inside (h : IsCrosscut C P p q) : q ∉ inside C := fun hq =>
  inside_subset_compl hq h.right_mem

/-- **The crosscut meets the curve exactly at its two endpoints.** Everything else on the
crosscut is inside the curve, hence off it. -/
theorem inter_eq (h : IsCrosscut C P p q) : P ∩ C = {p, q} := by
  refine Subset.antisymm (fun z hz => ?_) (pair_subset ⟨h.arc.left_mem, h.left_mem⟩
    ⟨h.arc.right_mem, h.right_mem⟩)
  by_contra hzpq
  exact inside_subset_compl (h.sdiff_subset ⟨hz.1, hzpq⟩) hz.2

/-- **The crosscut misses the outside of the curve entirely**: its endpoints are on the curve
and everything else is inside. This is the sentence the three-region half opens with. -/
theorem disjoint_outside (h : IsCrosscut C P p q) : Disjoint P (outside C) := by
  rw [disjoint_left]
  intro z hzP hzO
  by_cases hz : z ∈ ({p, q} : Set Plane)
  · rcases hz with rfl | rfl
    exacts [hzO.1 h.left_mem, hzO.1 h.right_mem]
  · exact disjoint_left.1 disjoint_inside_outside (h.sdiff_subset ⟨hzP, hz⟩) hzO

/-- `P ∩ C ⊆ A₁`: the crosscut meets the curve only in the two points that lie on *both* arcs.
This is the hypothesis `hP₁` of `Schoenflies.crosscut_cells`. -/
theorem inter_subset_arc (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    P ∩ C ⊆ A₁ := by
  rw [h.inter_eq]
  exact pair_subset hcut.fst.left_mem hcut.fst.right_mem

/-- `(A₁ ∪ P) ∩ C = A₁`: the curve `J₁` of the blueprint meets `C` exactly in the arc it was
built from. This is what turns clause (c) of `Schoenflies.crosscut_cells` into the labelling
lemma. -/
theorem arc_union_inter (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    (A₁ ∪ P) ∩ C = A₁ := by
  refine Subset.antisymm ?_ fun z hz => ⟨Or.inl hz, hcut.fst_subset hz⟩
  rintro z ⟨hz | hz, hzC⟩
  · exact hz
  · exact h.inter_subset_arc hcut ⟨hz, hzC⟩

/-- **`J₁ = A₁ ∪ P` is a Jordan curve.** The arc and the crosscut are two arcs from `p` to `q`
meeting only at those two points. -/
theorem isJordanCurve_union (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    IsJordanCurve (A₁ ∪ P) := by
  refine _root_.Schoenflies.isJordanCurve_union hcut.fst h.arc fun z hzA hzP => ?_
  have hz : z ∈ ({p, q} : Set Plane) := h.inter_eq ▸ ⟨hzP, hcut.fst_subset hzA⟩
  simpa using hz

/-! ### The two separating curves, and where the outside of `C` sits

This is the paragraph of the blueprint proof that pins the roles of `Wᵢ` and `Vᵢ`:
`Ω† = Ext(C)` is connected, unbounded and disjoint from `Jᵢ`, hence lies in `Ext(Jᵢ)`. -/

theorem isSeparating_curve (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) : IsSeparating C :=
  hjordan C h.curve

theorem isSeparating_union (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) : IsSeparating (A₁ ∪ P) :=
  hjordan _ (h.isJordanCurve_union hcut)

/-- **`Ext(C) ⊆ Ext(A ∪ P)`.** The outside of `C` is connected and misses `A ∪ P`, so it lies in
one component of the complement of `A ∪ P`; being unbounded, that component is unbounded, which
is what `Schoenflies.outside` records.

Stated for an arbitrary `A ⊆ C`, since that is all the argument uses. -/
theorem outside_subset_outside_union
    (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hA : A ⊆ C) : outside C ⊆ outside (A ∪ P) := by
  have hsep := h.isSeparating_curve hjordan
  have hsub : outside C ⊆ (A ∪ P)ᶜ := by
    rintro z hz (hzA | hzP)
    · exact hz.1 (hA hzA)
    · exact disjoint_left.1 h.disjoint_outside hzP hz
  intro z hz
  refine ⟨hsub hz, fun hb => hsep.not_isBounded_outside (hb.subset ?_)⟩
  exact hsep.isConnected_outside.isPreconnected.subset_connectedComponentIn hz hsub

/-- The pair `(Ext(C), Int(C))` in the shape `Schoenflies.crosscut_cells` takes for `(Ω, Ω')`,
with `Ω = Int(C)` the region the crosscut runs in. -/
theorem isRegionPair_curve (C : Set Plane) : IsRegionPair C (inside C) (outside C) :=
  Or.inl ⟨rfl, rfl⟩

/-- The pair `(Wᵢ, Vᵢ) = (Ext(Jᵢ), Int(Jᵢ))`. -/
theorem isRegionPair_union (J : Set Plane) : IsRegionPair J (outside J) (inside J) :=
  Or.inr ⟨rfl, rfl⟩

/-! ### The first half: `Int(A₁ ∪ P)` is a component of `Int(C) ∖ P` with closure meeting `C`
in `A₁`

Three applications of `Schoenflies.crosscut_cells`, one clause each. Everything is stated for the
arc `A₁`; `IsCutPair.symm` supplies the `A₂` instance. -/

/-- **`Int(A₁ ∪ P) ⊆ Int(C) ∖ P`.** Clause (a) of `lem:crosscut-cells`, first half. -/
theorem side_subset (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    inside (A₁ ∪ P) ⊆ inside C \ P :=
  cell_subset_region_diff (h.isSeparating_curve hjordan) (h.isSeparating_union hjordan hcut)
    (isRegionPair_curve C) (isRegionPair_union (A₁ ∪ P))
    (h.outside_subset_outside_union hjordan hcut.fst_subset) subset_union_right

/-- **`Int(A₁ ∪ P)` is a connected component of `Int(C) ∖ P`.** Clause (a) of
`lem:crosscut-cells`. -/
theorem side_isComponent (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    ∀ z ∈ inside (A₁ ∪ P), connectedComponentIn (inside C \ P) z = inside (A₁ ∪ P) :=
  cell_isComponent (h.isSeparating_curve hjordan) (h.isSeparating_union hjordan hcut)
    (isRegionPair_curve C) (isRegionPair_union (A₁ ∪ P))
    (h.outside_subset_outside_union hjordan hcut.fst_subset) subset_union_right
    (union_subset_union_left P hcut.fst_subset)

/-- **The labelling lemma: the closure of the side meets `C` exactly in its own arc.** Clause
(c) of `lem:crosscut-cells`. This is what makes `A ↦ inside (A ∪ P)` the correspondence
`lem:crosscut-side-correspondence` asks for, and it is what distinguishes the two sides. -/
theorem closure_side_inter (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    closure (inside (A₁ ∪ P)) ∩ C = A₁ := by
  rw [closure_cell_inter_curve (h.isSeparating_curve hjordan) (h.isSeparating_union hjordan hcut)
    (IsRegionOf.outside C) (isRegionPair_union (A₁ ∪ P))
    (h.outside_subset_outside_union hjordan hcut.fst_subset)]
  exact h.arc_union_inter hcut

/-- **The two sides are distinct.** Equal sides would have equal closures, hence equal arcs. -/
theorem side_ne (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    inside (A₁ ∪ P) ≠ inside (A₂ ∪ P) := by
  intro heq
  have h₁ := h.closure_side_inter hjordan hcut
  have h₂ := h.closure_side_inter hjordan hcut.symm
  rw [heq] at h₁
  exact hcut.ne (h₁.symm.trans h₂)

theorem side_nonempty (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) : (inside (A₁ ∪ P)).Nonempty :=
  (h.isSeparating_union hjordan hcut).isConnected_inside.nonempty

theorem isOpen_side (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) : IsOpen (inside (A₁ ∪ P)) :=
  (h.isSeparating_union hjordan hcut).isOpen_inside

theorem isConnected_side (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) : IsConnected (inside (A₁ ∪ P)) :=
  (h.isSeparating_union hjordan hcut).isConnected_inside

theorem isBounded_side (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    IsBounded (inside (A₁ ∪ P)) :=
  (h.isSeparating_union hjordan hcut).isBounded_inside

/-- **The boundary of the side is its own Jordan curve `A₁ ∪ P`.** -/
theorem frontier_side (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    frontier (inside (A₁ ∪ P)) = A₁ ∪ P :=
  (h.isSeparating_union hjordan hcut).frontier_inside

/-- The closure of the side is the side together with its boundary curve. Paired with
`closure_side_inter` this is the form `lem:crosscut-side-correspondence` reads the closure in. -/
theorem closure_side (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    closure (inside (A₁ ∪ P)) = inside (A₁ ∪ P) ∪ (A₁ ∪ P) :=
  (IsRegionOf.inside (A₁ ∪ P)).closure_eq (h.isSeparating_union hjordan hcut)

/-- The two sides are disjoint: they are distinct components of the same set. -/
theorem disjoint_sides (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    Disjoint (inside (A₁ ∪ P)) (inside (A₂ ∪ P)) := by
  rw [disjoint_left]
  intro z hz₁ hz₂
  exact h.side_ne hjordan hcut
    ((h.side_isComponent hjordan hcut z hz₁).symm.trans
      (h.side_isComponent hjordan hcut.symm z hz₂))

/-! ### The second half: there are no other components

`Schoenflies.crosscut_components_exhaust` applied to the two sides, which the previous section
has just shown to be distinct components. -/

/-- **Every component of `Int(C) ∖ P` is one of the two sides.** This is the "at most two"
half, `lem:crosscut-at-most-two`, applied to the two components `lem:crosscut-cells` produced. -/
theorem components_eq (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂)
    (hcollars : HasArcCollars (inside C) P) :
    ∀ z ∈ inside C \ P, connectedComponentIn (inside C \ P) z = inside (A₁ ∪ P) ∨
      connectedComponentIn (inside C \ P) z = inside (A₂ ∪ P) := by
  have hsep := h.isSeparating_curve hjordan
  obtain ⟨v₁, hv₁⟩ := h.side_nonempty hjordan hcut
  obtain ⟨v₂, hv₂⟩ := h.side_nonempty hjordan hcut.symm
  have hc₁ := h.side_isComponent hjordan hcut v₁ hv₁
  have hc₂ := h.side_isComponent hjordan hcut.symm v₂ hv₂
  have hexh := crosscut_components_exhaust hsep.isOpen_inside
    hsep.isConnected_inside.isPreconnected h.arc h.polygonal
    h.left_notMem_inside h.right_notMem_inside h.sdiff_subset hcollars
    (h.side_subset hjordan hcut hv₁) (h.side_subset hjordan hcut.symm hv₂)
    (by rw [hc₁, hc₂]; exact h.side_ne hjordan hcut)
  intro z hz
  rcases hexh z hz with hzz | hzz
  · rw [hc₁] at hzz
    exact Or.inl (h.side_isComponent hjordan hcut z hzz)
  · rw [hc₂] at hzz
    exact Or.inr (h.side_isComponent hjordan hcut.symm z hzz)

/-- **`Int(C) ∖ P` is the disjoint union of the two sides.** -/
theorem inside_diff_eq (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂)
    (hcollars : HasArcCollars (inside C) P) :
    inside C \ P = inside (A₁ ∪ P) ∪ inside (A₂ ∪ P) := by
  refine Subset.antisymm (fun z hz => ?_)
    (union_subset (h.side_subset hjordan hcut) (h.side_subset hjordan hcut.symm))
  rcases h.components_eq hjordan hcut hcollars z hz with heq | heq
  · exact Or.inl (heq ▸ mem_connectedComponentIn hz)
  · exact Or.inr (heq ▸ mem_connectedComponentIn hz)

end IsCrosscut

/-- **Theorem "Crosscut theorem", first sentence** (`thm:general-crosscut`). `Int(C) ∖ P` has
exactly two components, namely `Int(A₁ ∪ P)` and `Int(A₂ ∪ P)`.

"Exactly two" is spelled out: the two sets are nonempty, disjoint, each is a component, they
cover, they are distinct, and every component is one of them. The last two clauses are the
labelling `closure (inside (Aᵢ ∪ P)) ∩ C = Aᵢ`, which is what tells the two apart. Each clause
is separately available as a lemma in the `Schoenflies.IsCrosscut` namespace; this bundle exists
only so that the blueprint statement appears once, in one place. -/
theorem general_crosscut (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂)
    (hcollars : HasArcCollars (inside C) P) :
    inside C \ P = inside (A₁ ∪ P) ∪ inside (A₂ ∪ P) ∧
      Disjoint (inside (A₁ ∪ P)) (inside (A₂ ∪ P)) ∧
      (inside (A₁ ∪ P)).Nonempty ∧ (inside (A₂ ∪ P)).Nonempty ∧
      inside (A₁ ∪ P) ≠ inside (A₂ ∪ P) ∧
      (∀ z ∈ inside (A₁ ∪ P), connectedComponentIn (inside C \ P) z = inside (A₁ ∪ P)) ∧
      (∀ z ∈ inside (A₂ ∪ P), connectedComponentIn (inside C \ P) z = inside (A₂ ∪ P)) ∧
      (∀ z ∈ inside C \ P, connectedComponentIn (inside C \ P) z = inside (A₁ ∪ P) ∨
        connectedComponentIn (inside C \ P) z = inside (A₂ ∪ P)) ∧
      closure (inside (A₁ ∪ P)) ∩ C = A₁ ∧ closure (inside (A₂ ∪ P)) ∩ C = A₂ :=
  ⟨h.inside_diff_eq hjordan hcut hcollars, h.disjoint_sides hjordan hcut,
    h.side_nonempty hjordan hcut, h.side_nonempty hjordan hcut.symm, h.side_ne hjordan hcut,
    h.side_isComponent hjordan hcut, h.side_isComponent hjordan hcut.symm,
    h.components_eq hjordan hcut hcollars, h.closure_side_inter hjordan hcut,
    h.closure_side_inter hjordan hcut.symm⟩

/-! ### The three regions of `ℝ² ∖ (C ∪ P)`

The blueprint's final paragraph. `P` misses `Ext(C)`, so the complement of `C ∪ P` splits as
`Ext(C) ⊔ (Int(C) ∖ P)`; the first half has just split the second summand in two; and each of
the three pieces is a component of the whole because its boundary misses it
(`lem:clopen-component`, here `Schoenflies.Plane.connectedComponentIn_eq_of_frontier_disjoint`). -/

namespace IsCrosscut

/-- `ℝ² ∖ (C ∪ P) = Ext(C) ⊔ (Int(C) ∖ P)`. The crosscut lies wholly in `C ∪ Int(C)`, so
removing it from the complement of `C` costs the outside nothing. -/
theorem compl_eq (h : IsCrosscut C P p q) : (C ∪ P)ᶜ = outside C ∪ (inside C \ P) := by
  refine Subset.antisymm (fun z hz => ?_) ?_
  · have hzC : z ∉ C := fun hzc => hz (Or.inl hzc)
    have hzP : z ∉ P := fun hzp => hz (Or.inr hzp)
    have hz' : z ∈ inside C ∪ outside C := by rw [inside_union_outside]; exact hzC
    rcases hz' with hzi | hzo
    · exact Or.inr ⟨hzi, hzP⟩
    · exact Or.inl hzo
  · rintro z (hzo | ⟨hzi, hzP⟩) (hzc | hzp)
    · exact hzo.1 hzc
    · exact disjoint_left.1 h.disjoint_outside hzp hzo
    · exact hzi.1 hzc
    · exact hzP hzp

/-- `ℝ² ∖ (C ∪ P) = Ext(C) ⊔ Int(A₁ ∪ P) ⊔ Int(A₂ ∪ P)`: the three regions, as sets. -/
theorem compl_eq_three (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂)
    (hcollars : HasArcCollars (inside C) P) :
    (C ∪ P)ᶜ = outside C ∪ inside (A₁ ∪ P) ∪ inside (A₂ ∪ P) := by
  rw [h.compl_eq, h.inside_diff_eq hjordan hcut hcollars, union_assoc]

theorem outside_subset_compl (h : IsCrosscut C P p q) : outside C ⊆ (C ∪ P)ᶜ := by
  rw [h.compl_eq]; exact subset_union_left

theorem side_subset_compl (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    inside (A₁ ∪ P) ⊆ (C ∪ P)ᶜ := by
  intro w hw
  obtain ⟨hwD, hwP⟩ := h.side_subset hjordan hcut hw
  rintro (hwC | hwP')
  · exact inside_subset_compl hwD hwC
  · exact hwP hwP'

/-- **`Ext(C)` is a region of `ℝ² ∖ (C ∪ P)`.** Its boundary is `C`, which misses that open
set; `lem:clopen-component` does the rest. -/
theorem outside_isComponent (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) :
    ∀ z ∈ outside C, connectedComponentIn (C ∪ P)ᶜ z = outside C := by
  have hsep := h.isSeparating_curve hjordan
  intro z hz
  refine Plane.connectedComponentIn_eq_of_frontier_disjoint hsep.isOpen_outside
    hsep.isConnected_outside.isPreconnected h.outside_subset_compl ?_ hz
  rw [hsep.frontier_outside]
  exact eq_empty_iff_forall_notMem.2 fun w hw => hw.2 (Or.inl hw.1)

/-- **`Int(A₁ ∪ P)` is a region of `ℝ² ∖ (C ∪ P)`.** Its boundary is `A₁ ∪ P ⊆ C ∪ P`, which
misses that open set. -/
theorem side_isComponent_compl (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    ∀ z ∈ inside (A₁ ∪ P), connectedComponentIn (C ∪ P)ᶜ z = inside (A₁ ∪ P) := by
  have hJ := h.isSeparating_union hjordan hcut
  intro z hz
  refine Plane.connectedComponentIn_eq_of_frontier_disjoint hJ.isOpen_inside
    hJ.isConnected_inside.isPreconnected (h.side_subset_compl hjordan hcut) ?_ hz
  rw [hJ.frontier_inside]
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro w ⟨hwA | hwP, hw⟩
  · exact hw (Or.inl (hcut.fst_subset hwA))
  · exact hw (Or.inr hwP)

/-- **Every region of `ℝ² ∖ (C ∪ P)` is one of the three.** -/
theorem three_regions (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂)
    (hcollars : HasArcCollars (inside C) P) :
    ∀ z ∈ (C ∪ P)ᶜ, connectedComponentIn (C ∪ P)ᶜ z = outside C ∨
      connectedComponentIn (C ∪ P)ᶜ z = inside (A₁ ∪ P) ∨
      connectedComponentIn (C ∪ P)ᶜ z = inside (A₂ ∪ P) := by
  intro z hz
  rw [h.compl_eq_three hjordan hcut hcollars] at hz
  rcases hz with (hz | hz) | hz
  · exact Or.inl (h.outside_isComponent hjordan z hz)
  · exact Or.inr (Or.inl (h.side_isComponent_compl hjordan hcut z hz))
  · exact Or.inr (Or.inr (h.side_isComponent_compl hjordan hcut.symm z hz))

/-- The outside of `C` is disjoint from either side, since the sides lie inside `C`. -/
theorem disjoint_outside_side (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    Disjoint (outside C) (inside (A₁ ∪ P)) := by
  rw [disjoint_left]
  intro w hw hw'
  exact disjoint_left.1 disjoint_inside_outside (h.side_subset hjordan hcut hw').1 hw

/-- The outside of `C` is not a side: it is unbounded and every side is bounded. -/
theorem outside_ne_side (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    outside C ≠ inside (A₁ ∪ P) := by
  intro heq
  obtain ⟨w, hw⟩ := h.side_nonempty hjordan hcut
  exact disjoint_left.1 (h.disjoint_outside_side hjordan hcut) (heq ▸ hw) hw

end IsCrosscut

/-- **Theorem "Crosscut theorem", second sentence** (`thm:general-crosscut`). `ℝ² ∖ (C ∪ P)` has
precisely three regions, whose boundaries are `C`, `A₁ ∪ P` and `A₂ ∪ P`.

The three are named: `Ext(C)`, `Int(A₁ ∪ P)`, `Int(A₂ ∪ P)`. They cover, they are pairwise
disjoint and pairwise distinct, each is a component, every component is one of them, and the
three boundaries are as stated. "Pairwise distinct" is what makes this *three* regions and not
fewer; it is not a consequence of the covering, so it is a clause here. -/
theorem general_crosscut_three_regions
    (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂)
    (hcollars : HasArcCollars (inside C) P) :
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
  ⟨h.compl_eq_three hjordan hcut hcollars, h.outside_isComponent hjordan,
    h.side_isComponent_compl hjordan hcut, h.side_isComponent_compl hjordan hcut.symm,
    h.three_regions hjordan hcut hcollars,
    h.disjoint_outside_side hjordan hcut, h.disjoint_outside_side hjordan hcut.symm,
    h.disjoint_sides hjordan hcut,
    h.outside_ne_side hjordan hcut, h.outside_ne_side hjordan hcut.symm,
    h.side_ne hjordan hcut,
    (h.isSeparating_curve hjordan).frontier_outside,
    h.frontier_side hjordan hcut, h.frontier_side hjordan hcut.symm⟩

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/GeneralCrosscut.lean ======
