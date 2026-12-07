-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/Schoenflies/CrosscutEncloses.lean, DifferentialGeometry/External/Schoenflies/CrosscutExists.lean, DifferentialGeometry/External/Schoenflies/OuterChainClosed.lean, DifferentialGeometry/External/Schoenflies/ArcComplement.lean, DifferentialGeometry/External/Schoenflies/SquareCycle.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.Schoenflies.OuterChain
import Submission.DG.External.Schoenflies.CombinatorialInvariance
import Submission.DG.External.Schoenflies.ArcComplementPrep
import Submission.DG.External.Schoenflies.Graph.VertexSquares
import Submission.DG.External.Schoenflies.AccessibleJoin
import Submission.DG.External.Schoenflies.FaceCycles

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/Schoenflies/CrosscutEncloses.lean ======
section


/-!
# `thm:polygonal-crosscut` at the level of sets, and the geometric half of the outer-chain descent

The blueprint sentence this module discharges is one line of the proof of `lem:outer-chain`:

> The path `R` lies on one side of `C` and is a crosscut there. By `thm:polygonal-crosscut`,
> exactly one of the two cycles `R ∪ C₁`, `R ∪ C₂` encloses `x`.

`Graph.CrosscutEncloses` of `Schoenflies/OuterChain.lean` is that sentence weakened to *at least*
one, which is all the descent uses; the weakening is not undone here.

## One theorem, no case split

The blueprint — and the note in `Schoenflies/OuterChain.lean` — distinguishes the crosscut running
inside `C` (settled by `Schoenflies.crosscutSplitsRegion`) from the crosscut running outside it
(`Schoenflies.IsPolygonalCrosscut.inside_exactly_one`). **Neither case distinction is needed.**
Both are consequences of Lemma 2.7, the parity identity

    π_{A₁ ∪ P} + π_{A₂ ∪ P} = π_J        at *every* point of the plane,

which holds with no geometry whatever (`Schoenflies.parity_split`), together with the *one*
direction of Theorem 2.3 that needs no realization of the two spliced curves:

    a closed chain whose cover separates has crossing count `0` on the unbounded region

(`Schoenflies.parity_eq_zero_of_mem_outside_cover`). If `x` were outside both spliced curves the
identity would read `0 + 0 = π_J(x)`, whereas `π_J(x) = 1` because `x` is inside `J`. That is the
whole proof of `Schoenflies.crosscut_inside_at_least_one`, and it is uniform in which side the
crosscut runs on. The `ClosedPolygon`-level `Schoenflies.IsPolygonalCrosscut.inside_exactly_one`,
whose `SameEdges` hypotheses cannot be met at graph vertices (see the section docstring of
`Schoenflies/FaceCyclesLand.lean`), is therefore not used at all.

The price is that the conclusion is "at least one" rather than "exactly one": the converse
direction of Theorem 2.3 for the spliced curves — `π = 1` forces the bounded region — *does* need
them realized, and the descent does not want it.

## The set-level statement is the artefact

`Schoenflies.crosscut_inside_at_least_one` takes sets and arcs, not polygons and not graphs:

    `J` a polygonal Jordan curve, `A₁, A₂` arcs from `p` to `q` covering it, `P` a polygonal arc
    from `p` to `q` meeting `J` only at `p, q`; then a point inside `J` and off `P` is inside
    `A₁ ∪ P` or inside `A₂ ∪ P`.

That is `thm:polygonal-crosscut` in the shape every plane-graph consumer wants, and
`Graph.crosscutEnclosesOff` is a two-page corollary of it. A second general fact falls out on the
way: `Schoenflies.two_arcs_inter_of_union` — two arcs with the same ends that cover a Jordan curve
meet **exactly** at those ends. That removes the "the two arcs meet only at the cut points" clause
from every consumer's obligations, which matters here because `Graph.IsCycleCrosscut` does not
record it (see below).

## Two defects of the interface handed to this module — read before integrating

**1. `Graph.CrosscutEncloses` as stated on `main` is false**, and the deliverable is
`Graph.CrosscutEnclosesOff`, which is it plus one hypothesis: `x ∈ exterior H drawing`. Nothing in
`Graph.CrosscutEncloses` prevents `x` from lying **on the crosscut's own drawing**: `x` is only
assumed to be inside the cycle `C`, and a crosscut running inside `C` may pass through `x`. Then
`x ∈ (A₁ ∪ P) ∩ (A₂ ∪ P)`, so `x` is inside neither spliced curve and the conclusion fails.

**The repair costs the chain nothing.** `Graph.OuterOnPairs` already puts `x` off the whole chain
(`Graph.IsPlaneChain.mem_exterior_chain`), and every block lies inside the chain
(`Graph.pointSet_mono`), so the clause can be produced where it is needed instead of being carried.
`Graph.IsPlaneChain.descent_of_crosscutOff` below therefore proves `Graph.Descent` **exactly as it
stands on `main`**, and `Graph.IsPlaneChain.outer_chain_of_crosscutExists` is `lem:outer-chain` with
`Graph.CrosscutEncloses` discharged outright. Nothing in `Schoenflies/OuterChain.lean` has to
change; `Graph.CrosscutEncloses` should simply be deleted, together with
`Graph.IsPlaneChain.descent_of_crosscut` and `Graph.IsPlaneChain.outer_chain_of_crosscut`, which the
two theorems here replace.

**2. `Graph.IsCycleCrosscut` does not record that the two arcs meet only at the two cut points**,
although `Graph.IsCycleThrough.split_at` — the theorem that builds them — produces exactly that
clause. It is not needed here, because `Schoenflies.two_arcs_inter_of_union` recovers the geometric
consequence from the Jordan curve; but a consumer that wants the *combinatorial* statement will
have to add the field.

## Blueprint

* `Schoenflies.two_arcs_inter_of_union` — §1: two arcs with the same ends covering a Jordan curve
  meet exactly at those ends. General; belongs beside `Schoenflies.two_arcs_unique` in
  `Schoenflies/Realization.lean`.
* `Schoenflies.crosscut_inside_at_least_one` — **`thm:polygonal-crosscut`**, at the level of sets:
  a point inside the curve and off the crosscut is inside one of the two spliced curves.
* `Graph.IsDrawing.mem_edgesCover_of_mem_walkVertices` — the converse of
  `Graph.IsDrawing.mem_walkVertices_of_mem_edgesCover`; general, belongs in
  `Schoenflies/Graph/CycleJordan.lean`.
* `Graph.CrosscutEnclosesOff`, `Graph.crosscutEnclosesOff` — the geometric half of the descent
  step of `lem:outer-chain`: `Graph.CrosscutEncloses` with the missing hypothesis restored,
  **proved**.
* `Graph.IsPlaneChain.descent_of_crosscutOff` — `Graph.Descent` from `Graph.CrosscutExists` alone;
  a drop-in replacement for `Graph.IsPlaneChain.descent_of_crosscut`.
* `Graph.IsPlaneChain.outer_chain_of_crosscutExists` — **`lem:outer-chain`**, assuming only the
  combinatorial half `Graph.CrosscutExists`.
-/

open Bornology Set

namespace Schoenflies

/-! ## Two arcs that cover a Jordan curve meet at their ends

`Schoenflies.two_arcs_unique_of_isClosed` identifies a *given* two-arc splitting with any other
splitting whose two pieces are known to meet exactly at the two points. What a graph consumer has
is weaker: two arcs of a cycle whose union is the whole curve, with nothing said about their
intersection. This lemma supplies the intersection, by comparing with the splitting that
`Schoenflies.IsJordanCurve.two_arcs` produces out of nothing. -/

/-- **Two arcs with the same ends that cover a Jordan curve meet exactly at those ends.**

The proof is the `key` step of `Schoenflies.two_arcs_unique_of_isClosed` run against the reference
splitting: an arc from `p` to `q` inside the curve has connected complement-of-endpoints, so it
lands in one piece of any splitting whose two pieces meet exactly at `p, q`; the two arcs cannot
land in the same piece, since the other piece would then be just `{p, q}`; and once they land in
different pieces they exhaust them. -/
theorem two_arcs_inter_of_union {C A₁ A₂ : Set Plane} {p q : Plane} (hC : IsJordanCurve C)
    (hA1 : IsArcBetween A₁ p q) (hA2 : IsArcBetween A₂ p q) (hunion : A₁ ∪ A₂ = C) :
    A₁ ∩ A₂ = {p, q} := by
  have hpq : p ≠ q := hA1.ne
  have hpC : p ∈ C := by rw [← hunion]; exact Or.inl hA1.left_mem
  have hqC : q ∈ C := by rw [← hunion]; exact Or.inl hA1.right_mem
  obtain ⟨B₁, B₂, hB1, hB2, hBunion, hBinter⟩ := hC.two_arcs hpC hqC hpq
  have hB1C : B₁ ⊆ C := by rw [← hBunion]; exact Set.subset_union_left
  have hB2C : B₂ ⊆ C := by rw [← hBunion]; exact Set.subset_union_right
  have hA1C : A₁ ⊆ C := by rw [← hunion]; exact Set.subset_union_left
  have hA2C : A₂ ⊆ C := by rw [← hunion]; exact Set.subset_union_right
  -- An arc between the two points lies on one side of the reference splitting.
  have key : ∀ A : Set Plane, IsArcBetween A p q → A ⊆ C → A ⊆ B₁ ∨ A ⊆ B₂ := by
    intro A hAar hAC
    obtain ⟨hconn, hne⟩ := hAar.preconnected_diff
    have hsub : A \ {p, q} ⊆ B₁ᶜ ∪ B₂ᶜ := by
      intro w hw
      by_cases h1 : w ∈ B₁
      · by_cases h2 : w ∈ B₂
        · exact absurd (show w ∈ ({p, q} : Set Plane) by rw [← hBinter]; exact ⟨h1, h2⟩) hw.2
        · exact Or.inr h2
      · exact Or.inl h1
    have hnone : ¬ ((A \ {p, q}) ∩ (B₁ᶜ ∩ B₂ᶜ)).Nonempty := by
      rintro ⟨w, hw, h1, h2⟩
      have hwC : w ∈ C := hAC hw.1
      rw [← hBunion] at hwC
      exact hwC.elim h1 h2
    have hends : ∀ B : Set Plane, p ∈ B → q ∈ B → A \ {p, q} ⊆ B → A ⊆ B := by
      intro B hpB hqB hsub' w hw
      by_cases hwpq : w ∈ ({p, q} : Set Plane)
      · rcases hwpq with rfl | rfl
        exacts [hpB, hqB]
      · exact hsub' ⟨hw, hwpq⟩
    by_cases hcase : ((A \ {p, q}) ∩ B₁ᶜ).Nonempty
    · refine Or.inr (hends B₂ hB2.left_mem hB2.right_mem fun w hw => ?_)
      by_contra hwB2
      exact hnone (hconn _ _ hB1.isArc.isClosed.isOpen_compl hB2.isArc.isClosed.isOpen_compl
        hsub hcase ⟨w, hw, hwB2⟩)
    · refine Or.inl (hends B₁ hB1.left_mem hB1.right_mem fun w hw => ?_)
      by_contra hwB1
      exact hcase ⟨w, hw, hwB1⟩
  -- An arc is more than its two ends.
  have hbig : ∀ A : Set Plane, IsArcBetween A p q → ¬ A ⊆ ({p, q} : Set Plane) := by
    intro A hAar hsub
    obtain ⟨-, w, hw⟩ := hAar.preconnected_diff
    exact hw.2 (hsub hw.1)
  -- The two arcs cannot land in the same piece: the other piece would be just `{p, q}`.
  have hclash : ∀ B B' : Set Plane, B ∪ B' = C → B ∩ B' = {p, q} → IsArcBetween B' p q →
      A₁ ⊆ B → A₂ ⊆ B → False := by
    intro B B' hBB hBBi hB' h1 h2
    refine hbig B' hB' fun w hw => ?_
    rw [← hBBi]
    have hwC : w ∈ C := by rw [← hBB]; exact Or.inr hw
    rw [← hunion] at hwC
    exact hwC.elim (fun h => ⟨h1 h, hw⟩) fun h => ⟨h2 h, hw⟩
  -- Once they land in different pieces they exhaust them.
  have hfill : ∀ X Y X' Y' : Set Plane, X ∪ Y = C → X' ∩ Y' = {p, q} → X' ⊆ C →
      p ∈ X → q ∈ X → X ⊆ X' → Y ⊆ Y' → X = X' := by
    intro X Y X' Y' hXY hX'Y'i hX'C hpX hqX hXX hYY
    refine Set.Subset.antisymm hXX fun w hw => ?_
    have hwC : w ∈ C := hX'C hw
    rw [← hXY] at hwC
    rcases hwC with h | h
    · exact h
    · have hwpq : w ∈ ({p, q} : Set Plane) := by rw [← hX'Y'i]; exact ⟨hw, hYY h⟩
      rcases hwpq with rfl | rfl
      exacts [hpX, hqX]
  rcases key A₁ hA1 hA1C with h1 | h1 <;> rcases key A₂ hA2 hA2C with h2 | h2
  · exact absurd (hclash B₁ B₂ hBunion hBinter hB2 h1 h2) (by simp)
  · rw [hfill A₁ A₂ B₁ B₂ hunion hBinter hB1C hA1.left_mem hA1.right_mem h1 h2,
      hfill A₂ A₁ B₂ B₁ (by rw [Set.union_comm]; exact hunion)
        (by rw [Set.inter_comm]; exact hBinter) hB2C hA2.left_mem hA2.right_mem h2 h1]
    exact hBinter
  · rw [hfill A₁ A₂ B₂ B₁ hunion (by rw [Set.inter_comm]; exact hBinter) hB2C
        hA1.left_mem hA1.right_mem h1 h2,
      hfill A₂ A₁ B₁ B₂ (by rw [Set.union_comm]; exact hunion) hBinter hB1C
        hA2.left_mem hA2.right_mem h2 h1, Set.inter_comm]
    exact hBinter
  · exact absurd (hclash B₂ B₁ (by rw [Set.union_comm]; exact hBunion)
      (by rw [Set.inter_comm]; exact hBinter) hB1 h1 h2) (by simp)

/-! ## `thm:polygonal-crosscut` at the level of sets

The statement a plane-graph consumer wants: sets and arcs, no polygon presentation anywhere in the
hypotheses, and the two spliced curves named by the literal unions `Aᵢ ∪ P`. -/

/-- **The polygonal crosscut theorem, at the level of sets.** `J` is a polygonal Jordan curve, cut
by the two points `p, q` into the arcs `A₁, A₂`; `P` is a polygonal arc from `p` to `q` meeting `J`
in nothing but `p` and `q`. Then a point inside `J` and off `P` lies inside at least one of the two
spliced curves `A₁ ∪ P`, `A₂ ∪ P`.

Nothing is assumed about which side of `J` the crosscut runs on; the proof does not distinguish the
two cases of the blueprint. Nor is `A₁ ∩ A₂ = {p, q}` assumed — it is derived, by
`Schoenflies.two_arcs_inter_of_union`.

The route: present `J` as a `Schoenflies.PrePolygon` with `p` and `q` among its vertices
(`Schoenflies.exists_prePolygon_split`), identify the two given arcs with the two arcs of that
presentation (`Schoenflies.two_arcs_unique_of_isClosed`), and read the parity identity
`π_{A₁ ∪ P} + π_{A₂ ∪ P} = π_J` (`Schoenflies.parity_split`) at the point. Were the point outside
both spliced curves both left-hand terms would vanish
(`Schoenflies.parity_eq_zero_of_mem_outside_cover`, which needs no realization of `Aᵢ ∪ P`),
while the right-hand side is `1` because the point is inside `J`. -/
theorem crosscut_inside_at_least_one {J A₁ A₂ P : Set Plane} {p q x : Plane}
    (hJ : IsJordanCurve J) (hJpoly : IsPolygonal J) (hPpoly : IsPolygonal P)
    (hA1 : IsArcBetween A₁ p q) (hA2 : IsArcBetween A₂ p q) (hunion : A₁ ∪ A₂ = J)
    (hParc : IsArcBetween P p q) (hPJ : P ∩ J = {p, q})
    (hx : x ∈ inside J) (hxP : x ∉ P) :
    x ∈ inside (A₁ ∪ P) ∨ x ∈ inside (A₂ ∪ P) := by
  have hpq : p ≠ q := hA1.ne
  have hinter : A₁ ∩ A₂ = {p, q} := two_arcs_inter_of_union hJ hA1 hA2 hunion
  have hpJ : p ∈ J := by rw [← hunion]; exact Or.inl hA1.left_mem
  have hqJ : q ∈ J := by rw [← hunion]; exact Or.inl hA1.right_mem
  -- 1. Present the curve with the two cut points among its vertices.
  obtain ⟨m, C, a, k, hcar, hva, hvb, hk1, hk2⟩ := exists_prePolygon_split hJ hJpoly hpJ hqJ hpq
  have hk3 : k ≤ m + 3 := by omega
  have hDunion : C.arc a k ∪ C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) = J := by
    rw [C.arc_union a hk3, hcar]
  have hDinter : C.arc a k ∩ C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) = {p, q} := by
    rw [C.arc_inter a hk1 hk2, hva, hvb]
  have hD1n : ¬ C.arc a k ⊆ ({p, q} : Set Plane) := by
    rw [← hva, ← hvb]; exact C.arc_not_subset_endpoints a hk1 hk2
  have hD2n : ¬ C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ⊆ ({p, q} : Set Plane) := by
    have h := C.arc_not_subset_endpoints (a + (k : ZMod (m + 3))) (k := m + 3 - k)
      (by omega) (by omega)
    rw [zmod_add_sub_cancel hk3 a, hva, hvb, Set.pair_comm q p] at h
    exact h
  -- 2. The two arcs of the presentation are the two given arcs.
  have hids := two_arcs_unique_of_isClosed hunion hinter hDunion hDinter hA1 hA2
    (C.isCompact_arc a k).isClosed (C.isCompact_arc _ _).isClosed hD1n hD2n
  have harc1 : IsArcBetween (C.arc a k) p q := by
    rcases hids with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact e1 ▸ hA1
    · exact e2 ▸ hA2
  have harc2 : IsArcBetween (C.arc (a + (k : ZMod (m + 3))) (m + 3 - k)) p q := by
    rcases hids with ⟨-, e2⟩ | ⟨e1, -⟩
    · exact e2 ▸ hA2
    · exact e1 ▸ hA1
  have hD1J : C.arc a k ⊆ J := by rw [← hcar]; exact C.arc_subset_carrier a k
  have hD2J : C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ⊆ J := by
    rw [← hcar]; exact C.arc_subset_carrier _ _
  -- 3. The crosscut, as a vertex list in each direction and as an edge list.
  obtain ⟨ws, hwsne, hwhead, hwlast, hwpoly⟩ := hParc.exists_poly_eq hPpoly hpq
  obtain ⟨ws', hwsne', hwhead', hwlast', hwpoly'⟩ := hParc.reverse.exists_poly_eq hPpoly hpq.symm
  have hKcover : cover (segsOf ws) = P := by
    rw [cover_segsOf_eq (a := p) (b := q) (by rw [hwpoly]; exact hParc.left_mem)
      (by rw [hwpoly]; exact hParc.right_mem) hpq, hwpoly]
  have hKchain : IsChainFrom (segsOf ws) p q := by
    have h := isChainFrom_segsOf ws hwsne
    rwa [hwhead, hwlast] at h
  -- 4. The two curves of the split are separating: each is an arc glued to the crosscut.
  have hpolyD1P : IsPolygonal (C.arc a k ∪ P) :=
    ⟨C.arcList a k ++ ws', by
      rw [poly_append_of_eq (C.arcList_ne_nil a k) hwsne'
          (by rw [PrePolygon.getLast_arcList k C a, hvb, hwhead']),
        PrePolygon.poly_arcList_of_pos C a hk1, hwpoly']⟩
  have hpolyD2P : IsPolygonal (C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ∪ P) :=
    ⟨C.arcList (a + (k : ZMod (m + 3))) (m + 3 - k) ++ ws, by
      rw [poly_append_of_eq (C.arcList_ne_nil _ _) hwsne
          (by rw [PrePolygon.getLast_arcList (m + 3 - k) C _, zmod_add_sub_cancel hk3 a, hva,
            hwhead]),
        PrePolygon.poly_arcList_of_pos C _ (by omega : 1 ≤ m + 3 - k), hwpoly]⟩
  have hmeetP : ∀ (S : Set Plane), S ⊆ J → ∀ w ∈ S, w ∈ P → w = p ∨ w = q := by
    intro S hSJ w hw hwP
    have hmem : w ∈ ({p, q} : Set Plane) := by rw [← hPJ]; exact ⟨hwP, hSJ hw⟩
    simpa using hmem
  have hJ1 : IsSeparating (C.arc a k ∪ P) :=
    isSeparating_of_isJordanCurve (isJordanCurve_union harc1 hParc (hmeetP _ hD1J)) hpolyD1P
  have hJ2 : IsSeparating (C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ∪ P) :=
    isSeparating_of_isJordanCurve (isJordanCurve_union harc2 hParc (hmeetP _ hD2J)) hpolyD2P
  -- 5. A ray direction transverse to every edge in play.
  obtain ⟨u, hu, hlev⟩ := exists_direction_hgt_ne (C.pieces ++ segsOf ws) (by
    intro Q hQ
    rcases List.mem_append.1 hQ with h | h
    · exact C.pieces_nondeg Q h
    · exact segsOf_nondeg ws Q h)
  have hlevC : ∀ Q ∈ C.pieces, hgt u Q.1 ≠ hgt u Q.2 :=
    fun Q hQ => hlev Q (List.mem_append_left _ hQ)
  have hlevK : ∀ Q ∈ segsOf ws, hgt u Q.1 ≠ hgt u Q.2 :=
    fun Q hQ => hlev Q (List.mem_append_right _ hQ)
  have hlev1 : ∀ Q ∈ C.arcPieces a k ++ segsOf ws, hgt u Q.1 ≠ hgt u Q.2 :=
    hgt_ne_append (PrePolygon.arcPieces_hgt_ne hlevC) hlevK
  have hlev2 : ∀ Q ∈ C.arcPieces (a + (k : ZMod (m + 3))) (m + 3 - k) ++ segsOf ws,
      hgt u Q.1 ≠ hgt u Q.2 := hgt_ne_append (PrePolygon.arcPieces_hgt_ne hlevC) hlevK
  have hchain1 : IsChainFrom (C.arcPieces a k) p q := by
    have h := C.isChainFrom_arcPieces a k
    rwa [hva, hvb] at h
  have hchain2 : IsChainFrom (C.arcPieces (a + (k : ZMod (m + 3))) (m + 3 - k)) q p := by
    have h := C.isChainFrom_arcPieces (a + (k : ZMod (m + 3))) (m + 3 - k)
    rw [zmod_add_sub_cancel hk3 a] at h
    rwa [hva, hvb] at h
  have hclosed1 : IsClosedChain (C.arcPieces a k ++ segsOf ws) :=
    hchain1.isClosedChain_append hKchain
  have hclosed2 : IsClosedChain
      (C.arcPieces (a + (k : ZMod (m + 3))) (m + 3 - k) ++ segsOf ws) :=
    isChainFrom_self_iff.1 (hchain2.append hKchain)
  have hcov1 : cover (C.arcPieces a k ++ segsOf ws) = C.arc a k ∪ P := by
    rw [cover_append, hKcover]
    rfl
  have hcov2 : cover (C.arcPieces (a + (k : ZMod (m + 3))) (m + 3 - k) ++ segsOf ws)
      = C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ∪ P := by
    rw [cover_append, hKcover]
    rfl
  -- 6. Lemma 2.7: the two crossing counts add up to the curve's, at every point.
  have hsplit : ∀ w : Plane,
      parity u (C.arcPieces a k ++ segsOf ws) w
        + parity u (C.arcPieces (a + (k : ZMod (m + 3))) (m + 3 - k) ++ segsOf ws) w
        = parity u C.pieces w :=
    fun w => parity_split u (C.sameEdges_arcPieces_split a hk3) (List.Perm.refl _)
      (List.Perm.refl _) w
  -- 7. Outside both spliced curves the two counts vanish, and the sum cannot then be `1`.
  have main : x ∈ inside (C.arc a k ∪ P) ∨
      x ∈ inside (C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ∪ P) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hn1, hn2⟩ := hcon
    have hxJ : x ∉ J := (mem_inside_iff.1 hx).1
    have hx1 : x ∉ C.arc a k ∪ P := by
      rintro (h | h)
      exacts [hxJ (hD1J h), hxP h]
    have hx2 : x ∉ C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ∪ P := by
      rintro (h | h)
      exacts [hxJ (hD2J h), hxP h]
    have hout1 : x ∈ outside (C.arc a k ∪ P) := by
      have hm : x ∈ inside (C.arc a k ∪ P) ∪ outside (C.arc a k ∪ P) := by
        rw [inside_union_outside]; exact hx1
      exact hm.resolve_left hn1
    have hout2 : x ∈ outside (C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ∪ P) := by
      have hm : x ∈ inside (C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ∪ P) ∪
          outside (C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ∪ P) := by
        rw [inside_union_outside]; exact hx2
      exact hm.resolve_left hn2
    have hp1 : parity u (C.arcPieces a k ++ segsOf ws) x = 0 :=
      parity_eq_zero_of_mem_outside_cover hu hlev1 hclosed1 (by rw [hcov1]; exact hJ1)
        (by rw [hcov1]; exact hout1)
    have hp2 : parity u (C.arcPieces (a + (k : ZMod (m + 3))) (m + 3 - k) ++ segsOf ws) x = 0 :=
      parity_eq_zero_of_mem_outside_cover hu hlev2 hclosed2 (by rw [hcov2]; exact hJ2)
        (by rw [hcov2]; exact hout2)
    have hkey := hsplit x
    rw [hp1, hp2, C.parity_eq_one_of_mem_inside hu hlevC
      (show x ∈ inside C.carrier by rw [hcar]; exact hx)] at hkey
    exact absurd hkey (by decide)
  -- 8. Read the conclusion off the identification of the two arcs.
  rcases hids with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]; exact main
  · rw [e1, e2]; exact main.symm

end Schoenflies

namespace Graph

open scoped Graph

open Schoenflies

variable {β : Type*} {H F : Graph Plane β} {drawing : β → ℝ → Plane}

/-! ## What a walk visits lies on what it draws

`Graph.IsDrawing.mem_walkVertices_of_mem_edgesCover` goes the other way; this direction is the
first half of the proof of `Graph.IsDrawing.pointSet_pathGraphOf`, extracted. -/

/-- **Every vertex a nonempty walk visits lies on what the walk draws.** The source is an end of
the first edge; every other visited vertex is an end of one of the edges by definition. -/
theorem IsDrawing.mem_edgesCover_of_mem_walkVertices (h : IsDrawing H drawing) {u v y : Plane}
    {W : List β} (hW : H.IsWalk u W v) (hne : W ≠ []) (hy : y ∈ H.walkVertices u W) :
    y ∈ edgesCover drawing W := by
  rcases mem_walkVertices_iff.1 hy with rfl | ⟨g, hg, hinc⟩
  · exact hW.left_mem_edgesCover h hne
  · exact mem_edgesCover hg (h.inc_mem_edgeArc hinc)

/-! ## The geometric half of the descent step

`Graph.CrosscutEncloses` of `Schoenflies/OuterChain.lean`, plus the hypothesis it is missing. -/

/-- **`Graph.CrosscutEncloses` with the clause it is missing**: `x` is off the drawing of `H`.

Without it the statement is false — see the module docstring. `Graph.CrosscutEncloses` puts `x`
inside the cycle `C` and nothing more, so a crosscut running inside `C` may pass through `x`; then
`x` lies on both spliced curves and is inside neither. Everything else is
`Graph.CrosscutEncloses` verbatim, so that the substitution into
`Graph.IsPlaneChain.descent_of_crosscut` is mechanical once `Graph.Descent` carries the same
clause. -/
def CrosscutEnclosesOff (drawing : β → ℝ → Plane) (x : Plane) : Prop :=
  ∀ (H F : Graph Plane β), H.Finite → IsDrawing H drawing →
    (∀ g ∈ E(H), IsPolygonal (edgeArc drawing g)) → x ∈ exterior H drawing →
    ∀ (e : β) (u v a b : Plane) (D R D₁ D₂ : List β),
      H.IsCycleThrough e u v D → IsCycleCrosscut H F e u v D a b R D₁ D₂ →
      x ∈ inside (edgesCover drawing (e :: D)) →
      ∀ (e₁ e₂ : β) (u₁ v₁ u₂ v₂ : Plane) (T₁ T₂ : List β),
        H.IsCycleThrough e₁ u₁ v₁ T₁ → H.IsCycleThrough e₂ u₂ v₂ T₂ →
        (e₁ :: T₁).Perm (D₁ ++ R) → (e₂ :: T₂).Perm (D₂ ++ R) →
        x ∈ inside (edgesCover drawing (e₁ :: T₁)) ∨
          x ∈ inside (edgesCover drawing (e₂ :: T₂))

/-- **The geometric half of the descent step of `lem:outer-chain`.** "The path `R` lies on one side
of `C` and is a crosscut there; by `thm:polygonal-crosscut`, exactly one of the two cycles
`R ∪ C₁`, `R ∪ C₂` encloses `x`" — weakened to *at least* one, and with `x` required to be off the
drawing.

Everything geometric is `Schoenflies.crosscut_inside_at_least_one`; what happens here is the
translation of the graph data into its hypotheses. The two arcs of the cycle are arcs of the plane
by `Graph.IsDrawing.path_isArcBetween`, they cover the cycle's realisation because their edge lists
do, and they meet exactly at the two cut points by `Schoenflies.two_arcs_inter_of_union` — which is
why `Graph.IsCycleCrosscut` gets away with not recording that. That the crosscut meets the cycle
only at its ends is the `edges_new` and `interior` clauses read through
`Graph.IsDrawing.edge_inter`. -/
theorem crosscutEnclosesOff (drawing : β → ℝ → Plane) (x : Plane) :
    CrosscutEnclosesOff drawing x := by
  intro H F _ hd hpoly hxext e u v a b D R D₁ D₂ hcyc hcc hin e₁ e₂ u₁ v₁ u₂ v₂ T₁ T₂ _ _ hp₁ hp₂
  have hab : a ≠ b := hcc.ne
  have hRne : R ≠ [] := hcc.isPath.ne_nil hab
  have hD1ne : D₁ ≠ [] := hcc.arc₁.ne_nil hab
  have hD2ne : D₂ ≠ [] := hcc.arc₂.ne_nil hab.symm
  -- A cycle's detour is nonempty: its named edge joins two distinct vertices.
  have hDne : D ≠ [] := fun h0 =>
    hd.ne_of_isLink hcyc.isLink (h0 ▸ hcyc.isPath.isWalk).eq_of_nil
  -- The realisation of the cycle, and of the three edge lists.
  have hJcurve : IsJordanCurve (edgesCover drawing (e :: D)) := hd.cycle_isJordanCurve hcyc
  have hJpoly : IsPolygonal (edgesCover drawing (e :: D)) :=
    hd.isPolygonal_edgesCover hpoly hcyc.isWalk_cons (List.cons_ne_nil _ _)
  have hPpoly : IsPolygonal (edgesCover drawing R) :=
    hd.isPolygonal_edgesCover hpoly hcc.isPath.isWalk hRne
  have hA1 : IsArcBetween (edgesCover drawing D₁) a b := hd.path_isArcBetween hcc.arc₁ hD1ne
  have hA2 : IsArcBetween (edgesCover drawing D₂) a b :=
    (hd.path_isArcBetween hcc.arc₂ hD2ne).reverse
  have hParc : IsArcBetween (edgesCover drawing R) a b := hd.path_isArcBetween hcc.isPath hRne
  -- The two arcs cover the cycle, because their edge lists do.
  have hunion : edgesCover drawing D₁ ∪ edgesCover drawing D₂ = edgesCover drawing (e :: D) := by
    rw [← edgesCover_append]
    exact edgesCover_perm hcc.split
  -- The cut points lie on the cycle's realisation.
  have hcut : ∀ y : Plane, y ∈ H.walkVertices u D → y ∈ edgesCover drawing (e :: D) := by
    intro y hy
    exact edgesCover_mono (fun g hg => List.mem_cons_of_mem _ hg)
      (hd.mem_edgesCover_of_mem_walkVertices hcyc.isPath.isWalk hDne hy)
  -- **"No edge of `R` is an edge of `C`; its internal vertices do not lie on `C`."** Two distinct
  -- edges meet only at a vertex incident with both, so a common point of the two realisations is
  -- a vertex of the crosscut and of the cycle, hence one of the two cut points.
  have hPJ : edgesCover drawing R ∩ edgesCover drawing (e :: D) = {a, b} := by
    refine Set.Subset.antisymm (fun z hz => ?_) ?_
    · obtain ⟨hzR, hzJ⟩ := hz
      obtain ⟨g, hg, hzg⟩ := mem_edgesCover_iff.1 hzR
      obtain ⟨g', hg', hzg'⟩ := mem_edgesCover_iff.1 hzJ
      have hne : g ≠ g' := by
        rintro rfl
        refine hcc.edges_new g hg ?_
        rcases List.mem_cons.1 hg' with rfl | h
        · exact List.mem_append_right _ (List.mem_singleton_self _)
        · exact List.mem_append_left _ h
      obtain ⟨-, hincg, hincg'⟩ := hd.edge_inter (hcc.isPath.edge_mem hg)
        (hcyc.mem_edgeSet_cons hg') hne hzg hzg'
      have hzR' : z ∈ H.walkVertices a R := mem_walkVertices_of_mem_covered ⟨g, hg, hincg⟩
      have hzD : z ∈ H.walkVertices u D := by
        rcases List.mem_cons.1 hg' with rfl | h
        · rcases hincg'.eq_or_eq_of_isLink hcyc.isLink with rfl | rfl
          · exact mem_walkVertices_self
          · exact hcyc.isPath.target_mem_walkVertices
        · exact mem_walkVertices_of_mem_covered ⟨g', h, hincg'⟩
      rcases eq_or_ne z a with rfl | hza
      · exact Set.mem_insert _ _
      rcases eq_or_ne z b with rfl | hzb
      · exact Set.mem_insert_of_mem _ rfl
      exact absurd hzD (hcc.interior z hzR' hza hzb)
    · rintro z (rfl | rfl)
      · exact ⟨hParc.left_mem, hcut z hcc.mem_left⟩
      · exact ⟨hParc.right_mem, hcut z hcc.mem_right⟩
  -- **The clause `Graph.CrosscutEncloses` is missing**: `x` is off the crosscut, because it is off
  -- the whole drawing.
  have hxP : x ∉ edgesCover drawing R := fun hxR =>
    hxext (edgesCover_subset_pointSet (fun g hg => hcc.isPath.edge_mem hg) hxR)
  have hmain := crosscut_inside_at_least_one hJcurve hJpoly hPpoly hA1 hA2 hunion hParc hPJ
    hin hxP
  -- The two spliced cycles draw exactly the two unions.
  have hc₁ : edgesCover drawing (e₁ :: T₁) = edgesCover drawing D₁ ∪ edgesCover drawing R := by
    rw [edgesCover_perm hp₁, edgesCover_append]
  have hc₂ : edgesCover drawing (e₂ :: T₂) = edgesCover drawing D₂ ∪ edgesCover drawing R := by
    rw [edgesCover_perm hp₂, edgesCover_append]
  rw [hc₁, hc₂]
  exact hmain

/-! ## `lem:outer-chain` needs only the combinatorial half now

The extra hypothesis of `Graph.CrosscutEnclosesOff` does **not** have to be threaded through
`Graph.Descent`: the chain hypothesis `Graph.OuterOnPairs` already puts `x` off the whole chain
(`Graph.IsPlaneChain.mem_exterior_chain`), and every block of the chain lies inside it. So the
repair costs the interface nothing at all — `Graph.Descent` is used here exactly as it stands on
`main`, and the two theorems below are drop-in replacements for
`Graph.IsPlaneChain.descent_of_crosscut` and `Graph.IsPlaneChain.outer_chain_of_crosscut` with
`Graph.CrosscutEncloses` discharged. -/

namespace IsPlaneChain

variable {Γ : ℕ → Graph Plane β} {G : Graph Plane β} {n : ℕ} {x : Plane}

/-- **The descent step from its two halves**, with the geometric half taken in the corrected form
`Graph.CrosscutEnclosesOff`. The missing clause "`x` is off the drawing of the block" is supplied
from `Graph.OuterOnPairs`, so `Graph.Descent` is produced with its statement on `main` unchanged.
-/
theorem descent_of_crosscutOff (h : IsPlaneChain Γ drawing G n)
    (hout : OuterOnPairs Γ drawing n x) (hce : CrosscutExists Γ drawing n x)
    (hcen : CrosscutEnclosesOff drawing x) : Descent Γ drawing n x := by
  have hext : x ∈ exterior (chainUnion Γ 0 n) drawing := h.mem_exterior_chain hout
  intro i m him e u v D hcyc hin hA hB
  -- Every block of the chain sits inside the whole chain, so `x` is off it too.
  have hblock : chainUnion Γ i (m + 2) ≤ chainUnion Γ 0 n :=
    chainUnion_le fun p _ hp' =>
      h.le_block (i := 0) (m := n) (by omega) (Nat.zero_le p) (by omega)
  have hxb : x ∈ exterior (chainUnion Γ i (m + 2)) drawing :=
    fun hx => hext (pointSet_mono hblock hx)
  obtain ⟨a, b, R, D₁, D₂, hcc⟩ := hce i m him e u v D hcyc hin hA hB
  obtain ⟨e₁, e₂, u₁, v₁, u₂, v₂, T₁, T₂, hc₁, hc₂, hp₁, hp₂⟩ := exists_spliced_cycles hcyc hcc
  exact exists_cycle_edgesOutside_lt hcyc hcc.split.symm hcc.edges_mem hcc.outside₁ hcc.outside₂
    hc₁ hc₂ hp₁ hp₂
    (hcen _ _ (h.block_finite him) (h.block_isDrawing him) (h.block_polygonal him) hxb
      e u v a b D R D₁ D₂ hcyc hcc hin e₁ e₂ u₁ v₁ u₂ v₂ T₁ T₂ hc₁ hc₂ hp₁ hp₂)

/-- **`lem:outer-chain` (outer face of a chain), with the geometric half of the descent step
discharged.** Only `Graph.CrosscutExists` — the purely combinatorial construction of the crosscut
— is still assumed.

This is `Graph.IsPlaneChain.outer_chain_of_crosscut` with the argument `hcen` supplied by
`Graph.crosscutEnclosesOff`. -/
theorem outer_chain_of_crosscutExists (h : IsPlaneChain Γ drawing G n)
    (hout : OuterOnPairs Γ drawing n x) (hce : CrosscutExists Γ drawing n x) :
    x ∈ exterior (chainUnion Γ 0 n) drawing ∧
      ¬ IsBounded (face (chainUnion Γ 0 n) drawing x) :=
  h.outer_chain hout (h.descent_of_crosscutOff hout hce (crosscutEnclosesOff drawing x))

end IsPlaneChain

end Graph
end
-- ====== end DifferentialGeometry/External/Schoenflies/CrosscutEncloses.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/CrosscutExists.lean ======
section


/-!
# Building the crosscut of the outer-chain descent

`Graph.CrosscutExists`, the combinatorial half of the descent step of `lem:outer-chain`,
discharged. Nothing here is geometric: the only fact about the plane that enters is
`Graph.IsPlaneChain.disjoint_block_far`, "`Γ j` meets the earlier chain only through
`Γ (j-1)`", and it is used exactly twice, to say that a vertex cannot lie on both
`Γ i ∪ ⋯ ∪ Γ (j-2)` and `Γ j`.

## The blueprint's argument, and how it is formalised here

The blueprint chooses points `a, b` in the relative interiors of an edge of `Γ j` and an edge
of the earlier chain, cuts the cycle `C` there, observes that each of the two arcs must meet
`Γ (j-1)`, and takes a minimum-length path of `Γ (j-1)` between two *maximal subpaths of
`C ∩ Γ (j-1)`* lying on different arcs.

Cutting a cycle at interior points of two of its edges is, combinatorially, the statement that
two distinct edges `g₁ ≠ g₂` of the cycle split the remaining edges into two arcs
(`Graph.IsCycleThrough.split_at_edges`): the closed walk reads

  `… ─g₁→ p ─W₁→ q ─g₂→ q' ─W₂→ p' ─g₁→ …`

and the two arcs are `W₁` and `W₂`, whose visited sets `S₁`, `S₂` are **disjoint** and
**cover** the vertices of the cycle. That pair of facts replaces the notion of a maximal
subpath entirely:

* "`a` and `b` lie on different maximal subpaths of `C ∩ Γ (j-1)`" becomes `a ∈ S₁`, `b ∈ S₂`;
* the property of maximal subpaths that the argument actually consumes — that no subpath of
  `C ∩ Γ (j-1)` joins two of them — becomes `Graph.exists_isCycleCrosscut`'s hypothesis
  `hpres`: *every edge of the cycle that `Γ (j-1)` also has keeps both of its ends on the same
  side*. That is immediate here, because the only cycle edges joining the two sides are `g₁`
  and `g₂`, and neither is an edge of `Γ (j-1)`.

With that, walking along cycle edges of `Γ (j-1)` cannot cross from `S₁` to `S₂`, and all four
minimality clauses of `Graph.IsCycleCrosscut` fall out of one minimisation: among all walks of
`Γ (j-1)` from `S₁` to `S₂`, take one of least length.

* it is a path, because any walk between its own two ends is a competitor
  (`Graph.IsWalk.isPath_of_minLength`);
* its internal vertices miss `C`, because a vertex of `C` on it lies in `S₁` or in `S₂`, and
  either way one of the two halves is a strictly shorter competitor;
* no edge of it is an edge of `C`: such an edge has both ends on `C`, hence both ends among
  `{a, b}` by the previous clause, hence joins `S₁` to `S₂` while lying in `Γ (j-1)`, which
  `hpres` forbids;
* each arc of `C` between `a` and `b` carries an edge outside `Γ (j-1)`, since otherwise the
  arc itself would be a walk of cycle edges of `Γ (j-1)` from `S₁` to `S₂`.

## Two general lemmas

`Graph.IsPath.split_at_edge` (cut a path at one of its edges, with the two freshness clauses
`Graph.IsCycleThrough.split_aux` asks for) and `Graph.IsCycleThrough.rotate` (present a cycle
through any one of its edges) are general facts about walks with nothing to do with this
development; they are the missing companions of `Graph.IsPath.split_meet` and
`Graph.IsCycleThrough.split_at` and belong in `Schoenflies/Graph/Walk.lean` and
`Schoenflies/FaceCyclesProof.lean` respectively.

## Blueprint

* `Graph.IsPath.split_at_edge`, `Graph.IsCycleThrough.rotate`,
  `Graph.IsCycleThrough.split_at_edges` — "choose points `a, b` in the relative interiors of
  these two edges. The two arcs of the cycle `C` from `a` to `b` are internally disjoint",
  read combinatorially (`lem:outer-chain`).
* `Graph.exists_isCycleCrosscut` — "since `Γ_{j-1}` is connected, there is a path in `Γ_{j-1}`
  from `P` to `C ∖ V(P)`. Choose such a path `R` of minimum length …", the whole minimality
  paragraph of `lem:outer-chain`, with the chain abstracted away into the two sides `S₁, S₂`.
* `Graph.IsPlaneChain.crosscutExists` — **`Graph.CrosscutExists`**, the combinatorial half of
  the descent step of `lem:outer-chain`.
-/

open Set Schoenflies
open scoped Graph

namespace Graph

/-! ## Cutting a path at an edge, and rotating a cycle -/

section General

variable {α β : Type*} {G : Graph α β}

/-- **A path cut at one of its edges.** The two extra clauses are exactly what
`Graph.IsCycleThrough.split_aux` asks for: the near half never returns to the far end of the
cut edge, and a vertex reached by both halves is the near end of it.

This is the edge-indexed companion of `Graph.IsPath.split_meet`, which cuts at a vertex. -/
theorem IsPath.split_at_edge {u v : α} {W : List β} {g : β} (h : G.IsPath u W v) (hg : g ∈ W) :
    ∃ (W₁ W₂ : List β) (c d : α), W = W₁ ++ g :: W₂ ∧ G.IsPath u W₁ c ∧ G.IsLink g c d ∧
      G.IsPath d W₂ v ∧ c ∉ G.walkVertices d W₂ ∧
      ∀ z ∈ G.walkVertices u W₁, z ∈ G.walkVertices c (g :: W₂) → z = c := by
  induction h with
  | nil => simp at hg
  | @cons u w v f W hl hW hfresh ih =>
    rcases List.mem_cons.1 hg with rfl | hg'
    · exact ⟨[], W, u, w, rfl, .nil hl.left_mem, hl, hW, hfresh, fun z hz _ => by simpa using hz⟩
    obtain ⟨W₁, W₂, c, d, hWeq, h₁, hlg, h₂, hcd, hmeet⟩ := ih hg'
    have hsub₁ : W₁ ⊆ W := by rw [hWeq]; exact List.subset_append_left _ _
    have hsub₂ : g :: W₂ ⊆ W := by rw [hWeq]; exact List.subset_append_right _ _
    refine ⟨f :: W₁, W₂, c, d, by rw [hWeq]; rfl,
      .cons hl h₁ fun hmem => hfresh (walkVertices_mono hsub₁ hmem), hlg, h₂, hcd,
      fun z hz hz' => ?_⟩
    rcases mem_walkVertices_cons hl hz with hzu | hz''
    · -- The source of the extended prefix is fresh, so it cannot be reached by the far half.
      exfalso
      subst hzu
      refine hfresh ?_
      rcases mem_walkVertices_iff.1 hz' with heq | hcov
      · rw [heq]; exact walkVertices_mono hsub₁ h₁.target_mem_walkVertices
      · exact mem_walkVertices_of_mem_covered (coveredVertices_mono hsub₂ hcov)
    · exact hmeet z hz'' hz'

/-- **A cycle presented through any one of its edges.** `Graph.IsCycleThrough` names one edge
and one path; this re-presents the same cycle with a different edge named, which is what an
argument that has to start walking at a *given* edge needs. -/
theorem IsCycleThrough.rotate {e g : β} {u v : α} {D : List β} (hc : G.IsCycleThrough e u v D)
    (hg : g ∈ e :: D) :
    ∃ (c d : α) (W : List β), G.IsCycleThrough g c d W ∧ (g :: W).Perm (e :: D) := by
  rcases List.mem_cons.1 hg with rfl | hgD
  · exact ⟨u, v, D, hc, List.Perm.refl _⟩
  obtain ⟨A, B, c, d, hD, hA, hlg, hB, hcd, hmeet⟩ := hc.isPath.split_at_edge hgD
  have hne : c ≠ d := fun hh => hcd (hh ▸ mem_walkVertices_self)
  have hY : G.IsPath c [g] d := IsPath.single hlg hne
  -- A vertex reached both by the cut edge and by the far half is the far end of the cut edge.
  have hM2 : ∀ z ∈ G.walkVertices c [g], z ∈ G.walkVertices d B → z = d := by
    intro z hz hz'
    rcases mem_walkVertices_iff.1 hz with rfl | ⟨f, hf, hinc⟩
    · exact absurd hz' hcd
    obtain rfl : f = g := by simpa using hf
    rcases hinc.eq_or_eq_of_isLink hlg with rfl | rfl
    · exact absurd hz' hcd
    · rfl
  obtain ⟨hpath, hperm, -⟩ :=
    hc.split_aux (X := A) (Y := [g]) (Z := B) (by rw [hD]; rfl) hA hY hB hne hmeet hM2
  -- The rotated cycle does not reuse its own named edge.
  have hnodup : (A ++ g :: B).Nodup := hD ▸ hc.isPath.nodup
  obtain ⟨-, hnd, -⟩ := List.nodup_append.1 hnodup
  have hgB : g ∉ B := (List.nodup_cons.1 hnd).1
  have hgA : g ∉ A := fun hmem =>
    List.disjoint_of_nodup_append hnodup hmem List.mem_cons_self
  have hge : g ≠ e := fun hh => hc.notMem (hh ▸ hgD)
  refine ⟨d, c, B ++ e :: A, ⟨hlg.symm, hpath, ?_⟩, hperm⟩
  simp only [List.mem_append, List.mem_cons, not_or]
  exact ⟨hgB, hge, hgA⟩

/-- Both ends of an edge of a cycle are vertices of the cycle. -/
theorem IsCycleThrough.mem_walkVertices_of_inc {e f : β} {u v z : α} {D : List β}
    (hc : G.IsCycleThrough e u v D) (hf : f ∈ e :: D) (hz : G.Inc f z) :
    z ∈ G.walkVertices u D := by
  rcases List.mem_cons.1 hf with rfl | hfD
  · rcases hz.eq_or_eq_of_isLink hc.isLink with rfl | rfl
    · exact mem_walkVertices_self
    · exact hc.isPath.target_mem_walkVertices
  · exact mem_walkVertices_of_mem_covered ⟨f, hfD, hz⟩

/-- **A cycle cut at two of its edges is two arcs.** This is the blueprint's "choose points
`a, b` in the relative interiors of these two edges; the two arcs of the cycle `C` from `a` to
`b` are internally disjoint", with the two interior points replaced by the two edges
themselves: the closed walk reads `… ─g₁→ p ─W₁→ q ─g₂→ q' ─W₂→ p' ─g₁→ …`, and the two arcs
`W₁, W₂` visit disjoint sets of vertices which together are all the vertices of the cycle. -/
theorem IsCycleThrough.split_at_edges {e g₁ g₂ : β} {u v : α} {D : List β}
    (hc : G.IsCycleThrough e u v D) (hg₁ : g₁ ∈ e :: D) (hg₂ : g₂ ∈ e :: D) (hne : g₁ ≠ g₂) :
    ∃ (p p' q q' : α) (W₁ W₂ : List β),
      G.IsLink g₁ p' p ∧ G.IsPath p W₁ q ∧ G.IsLink g₂ q q' ∧ G.IsPath q' W₂ p' ∧
        (g₁ :: (W₁ ++ g₂ :: W₂)).Perm (e :: D) ∧
        Disjoint (G.walkVertices p W₁) (G.walkVertices q' W₂) ∧
        G.walkVertices u D = G.walkVertices p W₁ ∪ G.walkVertices q' W₂ := by
  obtain ⟨p, p', Wc, hrot, hrperm⟩ := hc.rotate hg₁
  have hg₂c : g₂ ∈ Wc := by
    rcases List.mem_cons.1 (hrperm.mem_iff.2 hg₂) with rfl | hmem
    · exact absurd rfl hne
    · exact hmem
  obtain ⟨W₁, W₂, q, q', hWc, hW₁, hlg₂, hW₂, hqfresh, hmeet⟩ := hrot.isPath.split_at_edge hg₂c
  have hperm : (g₁ :: (W₁ ++ g₂ :: W₂)).Perm (e :: D) := by rw [← hWc]; exact hrperm
  -- The far arc's vertices are among those the cut edge reaches, so a vertex of both arcs
  -- would be the near end of `g₂`, which the far arc misses.
  have hsub : G.walkVertices q' W₂ ⊆ G.walkVertices q (g₂ :: W₂) := by
    intro z hz
    rcases mem_walkVertices_iff.1 hz with rfl | hcov
    · exact mem_walkVertices_of_mem_covered ⟨g₂, List.mem_cons_self, hlg₂.inc_right⟩
    · exact mem_walkVertices_of_mem_covered (coveredVertices_mono (List.subset_cons_self _ _) hcov)
  have hdisj : Disjoint (G.walkVertices p W₁) (G.walkVertices q' W₂) := by
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    obtain rfl : z = q := hmeet z hz₁ (hsub hz₂)
    exact hqfresh hz₂
  -- Every vertex of the cycle lies on one of the two arcs, and conversely.
  have hmemC : ∀ (f : β) (z : α), f ∈ e :: D → G.Inc f z → z ∈ G.walkVertices u D :=
    fun _ _ hf hz => hc.mem_walkVertices_of_inc hf hz
  refine ⟨p, p', q, q', W₁, W₂, hrot.isLink.symm, hW₁, hlg₂, hW₂, hperm, hdisj,
    Set.Subset.antisymm (fun z hz => ?_) (Set.union_subset (fun z hz => ?_) fun z hz => ?_)⟩
  · -- A vertex of the cycle lies on an edge of it, hence on one of the two arcs.
    have hcov : z ∈ G.coveredVertices (e :: D) := by
      rcases mem_walkVertices_iff.1 hz with rfl | hcov
      · exact ⟨e, List.mem_cons_self, hc.isLink.inc_left⟩
      · exact coveredVertices_mono (List.subset_cons_self _ _) hcov
    obtain ⟨f, hf, hinc⟩ := hcov
    rcases List.mem_cons.1 (hperm.mem_iff.2 hf) with rfl | hf'
    · rcases hinc.eq_or_eq_of_isLink hrot.isLink with rfl | rfl
      · exact Or.inl mem_walkVertices_self
      · exact Or.inr hW₂.target_mem_walkVertices
    rcases List.mem_append.1 hf' with hf'' | hf''
    · exact Or.inl (mem_walkVertices_of_mem_covered ⟨f, hf'', hinc⟩)
    rcases List.mem_cons.1 hf'' with rfl | hf'''
    · rcases hinc.eq_or_eq_of_isLink hlg₂ with rfl | rfl
      · exact Or.inl hW₁.target_mem_walkVertices
      · exact Or.inr mem_walkVertices_self
    · exact Or.inr (mem_walkVertices_of_mem_covered ⟨f, hf''', hinc⟩)
  · rcases mem_walkVertices_iff.1 hz with heq | ⟨f, hf, hinc⟩
    · rw [heq]; exact hmemC g₁ p hg₁ hrot.isLink.inc_left
    · exact hmemC f z (hperm.mem_iff.1 (List.mem_cons_of_mem _ (List.mem_append_left _ hf))) hinc
  · rcases mem_walkVertices_iff.1 hz with heq | ⟨f, hf, hinc⟩
    · rw [heq]; exact hmemC g₂ q' hg₂ hlg₂.inc_right
    · exact hmemC f z (hperm.mem_iff.1
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hf)))) hinc

/-! ## The crosscut, from a two-sided cycle and a connected subgraph -/

/-- **The minimality paragraph of `lem:outer-chain`, with the chain abstracted away.**

The cycle `e :: D` of `H` has its vertices split into two disjoint sides `S₁, S₂` — in the
application, the two arcs cut off by an edge of `Γ j` and an edge of the earlier chain — in
such a way that no edge of the cycle lying in `F` joins the two sides (`hpres`). If `F` is
connected and has a vertex on each side, then a minimum-length path of `F` from one side to
the other is a crosscut of the cycle in the sense of `Graph.IsCycleCrosscut`.

`hpres` is what the blueprint's *maximal subpaths of `C ∩ Γ (j-1)`* are for: it is the only
property of them the argument uses, and here it is a one-line consequence of the two cut edges
being outside `F`. -/
theorem exists_isCycleCrosscut {H F : Graph α β} {e : β} {u v : α} {D : List β}
    (hcyc : H.IsCycleThrough e u v D) (hFH : F ≤ H) {S₁ S₂ : Set α}
    (hdisj : Disjoint S₁ S₂) (hcover : H.walkVertices u D = S₁ ∪ S₂)
    (hpres : ∀ f ∈ e :: D, f ∈ E(F) → ∀ z w, H.IsLink f z w → (z ∈ S₁ ↔ w ∈ S₁))
    (hconn : F.Connected) (ha : ∃ a ∈ S₁, a ∈ V(F)) (hb : ∃ b ∈ S₂, b ∈ V(F)) :
    ∃ (a b : α) (R D₁ D₂ : List β), IsCycleCrosscut H F e u v D a b R D₁ D₂ := by
  classical
  -- Walking along cycle edges that `F` also has never crosses from one side to the other.
  have hside : ∀ (a' b' : α) (T : List β), H.IsWalk a' T b' → (∀ f ∈ T, f ∈ E(F)) →
      (∀ f ∈ T, f ∈ e :: D) → a' ∈ S₁ → b' ∈ S₁ := by
    intro a' b' T hw
    induction hw with
    | nil => exact fun _ _ hm => hm
    | @cons z w b' f T hl hW ih =>
      intro hFe hCe hz
      exact ih (fun f' hf' => hFe f' (List.mem_cons_of_mem _ hf'))
        (fun f' hf' => hCe f' (List.mem_cons_of_mem _ hf'))
        ((hpres f (hCe f List.mem_cons_self) (hFe f List.mem_cons_self) z w hl).1 hz)
  -- **"Choose such a path `R` of minimum length."**
  obtain ⟨a₀, ha₀S, ha₀F⟩ := ha
  obtain ⟨b₀, hb₀S, hb₀F⟩ := hb
  have hex : ∃ k, ∃ (T : List β) (a b : α),
      T.length = k ∧ F.IsWalk a T b ∧ a ∈ S₁ ∧ b ∈ S₂ := by
    obtain ⟨T, hT⟩ := hconn.reaches ha₀F hb₀F
    exact ⟨T.length, T, a₀, b₀, rfl, hT, ha₀S, hb₀S⟩
  obtain ⟨T, a, b, hTlen, hTwalk, haS, hbS⟩ := Nat.find_spec hex
  have hmin : ∀ (T' : List β) (a' b' : α), F.IsWalk a' T' b' → a' ∈ S₁ → b' ∈ S₂ →
      T.length ≤ T'.length := by
    intro T' a' b' hw' h1 h2
    rw [hTlen]
    exact Nat.find_le ⟨T', a', b', rfl, hw', h1, h2⟩
  -- A shortest walk between its own two ends is a path.
  have hR : F.IsPath a T b := hTwalk.isPath_of_minLength fun W' hW' => hmin W' a b hW' haS hbS
  have hTedges : ∀ f ∈ T, f ∈ E(F) := fun f hf => hR.edge_mem hf
  have hab : a ≠ b := by
    rintro rfl
    exact Set.disjoint_left.1 hdisj haS hbS
  have haC : a ∈ H.walkVertices u D := by rw [hcover]; exact Or.inl haS
  have hbC : b ∈ H.walkVertices u D := by rw [hcover]; exact Or.inr hbS
  obtain ⟨D₁, D₂, harc₁, harc₂, hsplit, -⟩ := hcyc.split_at haC hbC hab
  -- **"Its internal vertices do not lie on `C`."**
  have hTvert : H.walkVertices a T = F.walkVertices a T := walkVertices_congr_of_le hFH hTedges
  have hinterior : ∀ y ∈ H.walkVertices a T, y ≠ a → y ≠ b → y ∉ H.walkVertices u D := by
    intro y hy hya hyb hyC
    rw [hTvert] at hy
    obtain ⟨T₁, T₂, hTcat, hT₁, hT₂, -⟩ := hR.split hy
    have hlen₁ : 1 ≤ T₁.length := by
      cases T₁ with
      | nil => exact absurd hT₁.isWalk.eq_of_nil.symm hya
      | cons _ _ => simp
    have hlen₂ : 1 ≤ T₂.length := by
      cases T₂ with
      | nil => exact absurd hT₂.isWalk.eq_of_nil hyb
      | cons _ _ => simp
    have hcat : T.length = T₁.length + T₂.length := by rw [hTcat, List.length_append]
    rw [hcover] at hyC
    rcases hyC with hy₁ | hy₂
    · have := hmin T₂ y b hT₂.isWalk hy₁ hbS
      omega
    · have := hmin T₁ a y hT₁.isWalk haS hy₂
      omega
  -- **"No edge of `R` is an edge of `C`."**
  have hedges_new : ∀ f ∈ T, f ∉ D ++ [e] := by
    intro f hf hfC
    have hfC' : f ∈ e :: D := by
      simp only [List.mem_append, List.mem_cons] at hfC ⊢
      tauto
    have hfF : f ∈ E(F) := hTedges f hf
    obtain ⟨z, w, hlfF⟩ := exists_isLink_of_mem_edgeSet hfF
    have hlf : H.IsLink f z w := hlfF.mono hFH
    have hz' : z = a ∨ z = b := by
      by_contra hcon
      push Not at hcon
      exact hinterior z (mem_walkVertices_of_mem_covered ⟨f, hf, hlf.inc_left⟩) hcon.1 hcon.2
        (hcyc.mem_walkVertices_of_inc hfC' hlf.inc_left)
    have hw' : w = a ∨ w = b := by
      by_contra hcon
      push Not at hcon
      exact hinterior w (mem_walkVertices_of_mem_covered ⟨f, hf, hlf.inc_right⟩) hcon.1 hcon.2
        (hcyc.mem_walkVertices_of_inc hfC' hlf.inc_right)
    have hzw : z ≠ w := by
      rintro rfl
      exact hR.not_isLoopAt hf z hlfF
    -- The edge would then join the two sides while lying in `F`.
    have hlink : H.IsLink f a b := by
      rcases hz' with rfl | rfl
      · rcases hw' with rfl | rfl
        · exact absurd rfl hzw
        · exact hlf
      · rcases hw' with rfl | rfl
        · exact hlf.symm
        · exact absurd rfl hzw
    refine Set.disjoint_left.1 hdisj (hside a b [f] (IsWalk.single hlink) ?_ ?_ haS) hbS
    · intro f' hf'
      rw [List.mem_singleton.1 hf']
      exact hfF
    · intro f' hf'
      rw [List.mem_singleton.1 hf']
      exact hfC'
  -- **"Each arc contains an edge outside `Γ (j-1)`."**
  have houtside : ∀ (T' : List β), H.IsWalk a T' b → (∀ f ∈ T', f ∈ e :: D) →
      ∃ f ∈ T', f ∉ E(F) := by
    intro T' hw hC
    by_contra hcon
    push Not at hcon
    exact Set.disjoint_left.1 hdisj (hside a b T' hw hcon hC haS) hbS
  have hD₁C : ∀ f ∈ D₁, f ∈ e :: D :=
    fun f hf => hsplit.mem_iff.1 (List.mem_append_left _ hf)
  have hD₂C : ∀ f ∈ D₂, f ∈ e :: D :=
    fun f hf => hsplit.mem_iff.1 (List.mem_append_right _ hf)
  obtain ⟨f₂, hf₂, hf₂F⟩ := houtside D₂.reverse harc₂.reverse.isWalk
    fun f hf => hD₂C f (List.mem_reverse.1 hf)
  exact ⟨a, b, T, D₁, D₂,
    { ne := hab
      arc₁ := harc₁
      arc₂ := harc₂
      split := hsplit
      isPath := hR.mono hFH
      mem_left := haC
      mem_right := hbC
      edges_mem := hTedges
      edges_new := hedges_new
      interior := hinterior
      outside₁ := houtside D₁ harc₁.isWalk hD₁C
      outside₂ := ⟨f₂, List.mem_reverse.1 hf₂, hf₂F⟩ }⟩

end General

/-! ## The descent step's crosscut -/

section Chain

variable {β : Type*} {Γ : ℕ → Graph Plane β} {G : Graph Plane β} {drawing : β → ℝ → Plane}
variable {n : ℕ}

/-- **`Graph.CrosscutExists`, discharged.** From a cycle of the block
`Γ i ∪ ⋯ ∪ Γ (i+m+2)` carrying an edge of `Γ (i+m+2)` and an edge of the earlier chain, both
outside `Γ (i+m+1)`, build a crosscut of that cycle inside `Γ (i+m+1)`.

The two named edges cut the cycle into two arcs (`Graph.IsCycleThrough.split_at_edges`). Each
arc has a vertex in `Γ (i+m+1)`: walking along it from the edge of `Γ (i+m+2)` to the edge of
the earlier chain leaves `V(Γ (i+m+2))` at some edge, and that edge belongs neither to
`Γ (i+m+2)` (both its ends would stay inside) nor to the earlier chain (its end inside
`V(Γ (i+m+2))` would then lie on both, which
`Graph.IsPlaneChain.disjoint_block_far` forbids), so it belongs to `Γ (i+m+1)`. The rest is
`Graph.exists_isCycleCrosscut`. -/
theorem IsPlaneChain.crosscutExists (h : IsPlaneChain Γ drawing G n) {x : Plane} :
    CrosscutExists Γ drawing n x := by
  intro i m him e u v D hcyc _hin hA hB
  obtain ⟨gA, hgAC, hgAJ, hgAF⟩ := hA
  obtain ⟨gB, hgBC, hgBL, hgBF⟩ := hB
  -- The three pieces of the block, inside the block.
  have hFH : Γ (i + m + 1) ≤ chainUnion Γ i (m + 2) := h.le_block him (by omega) (by omega)
  have hJH : Γ (i + m + 2) ≤ chainUnion Γ i (m + 2) := h.le_block him (by omega) (by omega)
  have hLH : chainUnion Γ i m ≤ chainUnion Γ i (m + 2) :=
    chainUnion_le fun p hp _ => h.le_block him hp (by omega)
  -- Every edge of the block is an edge of one of the three.
  have hsplit : ∀ f ∈ E(chainUnion Γ i (m + 2)),
      f ∈ E(chainUnion Γ i m) ∨ f ∈ E(Γ (i + m + 1)) ∨ f ∈ E(Γ (i + m + 2)) := by
    intro f hf
    obtain ⟨p, hp, hp', hfp⟩ := mem_edgeSet_chainUnion.1 hf
    rcases Nat.lt_or_ge p (i + m + 1) with hlt | hge
    · exact Or.inl (mem_edgeSet_chainUnion.2 ⟨p, hp, by omega, hfp⟩)
    rcases Nat.lt_or_ge p (i + m + 2) with hlt' | hge'
    · obtain rfl : p = i + m + 1 := by omega
      exact Or.inr (Or.inl hfp)
    · obtain rfl : p = i + m + 2 := by omega
      exact Or.inr (Or.inr hfp)
  -- **"`Γ j` meets the earlier chain only through `Γ (j-1)`."** The only geometry used.
  have hVdisj : ∀ z : Plane, z ∈ V(chainUnion Γ i m) → z ∈ V(Γ (i + m + 2)) → False := by
    intro z hz hz'
    exact Set.disjoint_left.1 (h.disjoint_block_far (by omega))
      (vertexSet_subset_pointSet hz) (vertexSet_subset_pointSet hz')
  have hgAB : gA ≠ gB := by
    rintro rfl
    obtain ⟨p, hp, hp', hgp⟩ := mem_edgeSet_chainUnion.1 hgBL
    exact Set.disjoint_left.1
      (h.disjoint_edgeSet (p := p) (q := i + m + 2) (by omega) (by omega) (by omega)) hgp hgAJ
  obtain ⟨p₀, p₁, q₀, q₁, W₁, W₂, hlA, hW₁, hlB, hW₂, hperm, hdisj, hcover⟩ :=
    hcyc.split_at_edges hgAC hgBC hgAB
  have hlAJ : (Γ (i + m + 2)).IsLink gA p₁ p₀ := (hJH.isLink_iff hgAJ).2 hlA
  have hlBL : (chainUnion Γ i m).IsLink gB q₀ q₁ := (hLH.isLink_iff hgBL).2 hlB
  -- Neither cut edge is an edge of `Γ (i+m+1)`, so every cycle edge that is keeps its two
  -- ends on one arc.
  have hpres : ∀ f ∈ e :: D, f ∈ E(Γ (i + m + 1)) → ∀ z w : Plane,
      (chainUnion Γ i (m + 2)).IsLink f z w →
      (z ∈ (chainUnion Γ i (m + 2)).walkVertices p₀ W₁ ↔
        w ∈ (chainUnion Γ i (m + 2)).walkVertices p₀ W₁) := by
    intro f hfC hfF z w hlf
    have hfA : f ≠ gA := fun hh => hgAF (hh ▸ hfF)
    have hfB : f ≠ gB := fun hh => hgBF (hh ▸ hfF)
    have hfW : f ∈ W₁ ∨ f ∈ W₂ := by
      rcases List.mem_cons.1 (hperm.mem_iff.2 hfC) with rfl | hmem
      · exact absurd rfl hfA
      rcases List.mem_append.1 hmem with hmem' | hmem'
      · exact Or.inl hmem'
      rcases List.mem_cons.1 hmem' with rfl | hmem''
      · exact absurd rfl hfB
      · exact Or.inr hmem''
    rcases hfW with hfW | hfW
    · exact iff_of_true (mem_walkVertices_of_mem_covered ⟨f, hfW, hlf.inc_left⟩)
        (mem_walkVertices_of_mem_covered ⟨f, hfW, hlf.inc_right⟩)
    · refine iff_of_false (fun hz => ?_) fun hw => ?_
      · exact Set.disjoint_left.1 hdisj hz
          (mem_walkVertices_of_mem_covered ⟨f, hfW, hlf.inc_left⟩)
      · exact Set.disjoint_left.1 hdisj hw
          (mem_walkVertices_of_mem_covered ⟨f, hfW, hlf.inc_right⟩)
  -- **"Each of those two arcs must meet `Γ (j-1)`."** First arc.
  have hclaimA : ∃ a ∈ (chainUnion Γ i (m + 2)).walkVertices p₀ W₁, a ∈ V(Γ (i + m + 1)) := by
    have hwalk : (chainUnion Γ i (m + 2)).IsWalk p₁ (gA :: (W₁ ++ [gB])) q₁ :=
      .cons hlA (hW₁.isWalk.append (IsWalk.single hlB))
    obtain ⟨f, hf, z, w, hlf, hzJ, hwJ⟩ := hwalk.crossing (S := V(Γ (i + m + 2)))
      hlAJ.left_mem fun hh => hVdisj q₁ hlBL.right_mem hh
    have hfJ : f ∉ E(Γ (i + m + 2)) := fun hh => hwJ ((hJH.isLink_iff hh).2 hlf).right_mem
    have hfL : f ∉ E(chainUnion Γ i m) := fun hh =>
      hVdisj z ((hLH.isLink_iff hh).2 hlf).left_mem hzJ
    have hfF : f ∈ E(Γ (i + m + 1)) := by
      rcases hsplit f hlf.edge_mem with hh | hh | hh
      · exact absurd hh hfL
      · exact hh
      · exact absurd hh hfJ
    have hfW₁ : f ∈ W₁ := by
      rcases List.mem_cons.1 hf with rfl | hf'
      · exact absurd hfF hgAF
      rcases List.mem_append.1 hf' with hf'' | hf''
      · exact hf''
      · obtain rfl : f = gB := by simpa using hf''
        exact absurd hfF hgBF
    exact ⟨z, mem_walkVertices_of_mem_covered ⟨f, hfW₁, hlf.inc_left⟩,
      ((hFH.isLink_iff hfF).2 hlf).left_mem⟩
  -- Second arc, with the roles of the two ends of the chain exchanged.
  have hclaimB : ∃ b ∈ (chainUnion Γ i (m + 2)).walkVertices q₁ W₂, b ∈ V(Γ (i + m + 1)) := by
    have hwalk : (chainUnion Γ i (m + 2)).IsWalk q₁ (W₂ ++ [gA]) p₀ :=
      hW₂.isWalk.append (IsWalk.single hlA)
    obtain ⟨f, hf, z, w, hlf, hzL, hwL⟩ := hwalk.crossing (S := V(chainUnion Γ i m))
      hlBL.right_mem fun hh => hVdisj p₀ hh hlAJ.right_mem
    have hfL : f ∉ E(chainUnion Γ i m) := fun hh => hwL ((hLH.isLink_iff hh).2 hlf).right_mem
    have hfJ : f ∉ E(Γ (i + m + 2)) := fun hh =>
      hVdisj z hzL ((hJH.isLink_iff hh).2 hlf).left_mem
    have hfF : f ∈ E(Γ (i + m + 1)) := by
      rcases hsplit f hlf.edge_mem with hh | hh | hh
      · exact absurd hh hfL
      · exact hh
      · exact absurd hh hfJ
    have hfW₂ : f ∈ W₂ := by
      rcases List.mem_append.1 hf with hf' | hf'
      · exact hf'
      · obtain rfl : f = gA := by simpa using hf'
        exact absurd hfF hgAF
    exact ⟨z, mem_walkVertices_of_mem_covered ⟨f, hfW₂, hlf.inc_left⟩,
      ((hFH.isLink_iff hfF).2 hlf).left_mem⟩
  exact exists_isCycleCrosscut hcyc hFH hdisj hcover hpres
    (h.twoConnected _ (by omega)).connected hclaimA hclaimB

end Chain

end Graph
end
-- ====== end DifferentialGeometry/External/Schoenflies/CrosscutExists.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/OuterChainClosed.lean ======
section


/-!
# `lem:outer-chain`, with nothing assumed

`Schoenflies/OuterChain.lean` proves the outer-chain lemma from `Graph.Descent`, the middle
paragraph of the blueprint's proof, which it states and assumes. `Descent` splits into a
combinatorial half and a geometric half, and the two are proved in the two modules imported
here. This file is the one line that puts them together.

The split was worth making. The combinatorial half is a minimisation over walks with no
geometry in it at all; the geometric half is one plane graph, one cycle and one crosscut, with
no chain. Neither module has to know the other exists, and the geometric half turned out to be
**false as the assumed version stated it** — see the counterexample recorded in
`Schoenflies/OuterChain.lean` where that version used to stand. Had the gap been a `sorry`
instead of a named hypothesis, the falsity would have surfaced only when someone came back to
fill it in, and every consumer written in the meantime would have been built on sand.

## Blueprint

* `Graph.IsPlaneChain.outer_chain'` — **`lem:outer-chain`**: if `x` is in the outer face of
  every consecutive pair `Γ p ∪ Γ (p+1)`, it is in the outer face of `Γ 0 ∪ ⋯ ∪ Γ n`. Same
  statement as `Graph.IsPlaneChain.outer_chain`, with its hypothesis discharged.
-/

open Set Schoenflies
open scoped Graph

namespace Graph

variable {β : Type*} {Γ : ℕ → Graph Plane β} {G : Graph Plane β} {drawing : β → ℝ → Plane}
  {n : ℕ} {x : Plane}

namespace IsPlaneChain

/-- **`lem:outer-chain`.** Let `Γ 0, …, Γ n` (`n ≥ 2`) be finite 2-connected polygonal plane
graphs inside one ambient plane graph, consecutive ones sharing at least two vertices and
nonconsecutive ones disjoint. If `x` is in the outer face of every consecutive pair, it is in
the outer face of the whole chain.

"In the outer face" is spelled as everywhere in this development: off the drawing, with an
unbounded face through it. -/
theorem outer_chain' (h : IsPlaneChain Γ drawing G n) (hout : OuterOnPairs Γ drawing n x) :
    x ∈ exterior (chainUnion Γ 0 n) drawing ∧
      ¬ Bornology.IsBounded (face (chainUnion Γ 0 n) drawing x) :=
  h.outer_chain_of_crosscutExists hout h.crosscutExists

end IsPlaneChain

end Graph
end
-- ====== end DifferentialGeometry/External/Schoenflies/OuterChainClosed.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/ArcComplement.lean ======
section


/-!
# A simple arc does not separate the plane

`thm:arc-complement`.  Two points off a simple arc `A` are covered by a chain of small
axis-parallel squares strung along `A`; the two points lie in the outer face of every
consecutive pair of links, hence — by `lem:outer-chain` — in the outer face of the whole chain,
which is an open connected set missing `A`.  `lem:polygonal-connected` then joins them there.

## The single-ambient-graph obligation, and how it is met

`Graph.IsPlaneChain` requires every link `Γ i` to be a subgraph of **one** ambient plane graph
with **one** drawing.  A link built as the polygonal overlay of its own squares would *not*
qualify: the total overlay cuts those same segments at the crossings with the squares of other
links as well, so a sub-overlay has edges the total overlay has subdivided further.

The construction is therefore inverted.  `familyPieces c N r` is **one** list holding the four
sides of every small square; `familyOverlay c N r` is the one overlay of that list; and a link
is carved out of it by restricting the *edge set*:

* `segGraph S` — the plane graph spanned by a set `S` of straight edges, with the ends of those
  edges as vertices.  `overlayGraph pieces points = segGraph {Q | Q ∈ overlayPieces pieces
  points}` holds by `rfl`, so `segGraph_mono` turns a subset of the overlay's edges into a
  subgraph of the overlay with nothing to prove.
* `squareGraph pieces points c r` — the edges of the overlay lying on the boundary of the square
  of radius `r` about `c`, spanned.  It occupies exactly that boundary
  (`pointSet_squareGraph`), and every cut point on the boundary is one of its vertices
  (`mem_vertexSet_squareGraph`), which is what `Graph.IsTwoConnected.union` needs.
* `familyChain c N m r i` — the `i`-th link: `Graph.chainUnion` of the `m + 1` square graphs of
  the `i`-th coarse subarc.  Consecutive links share the square at the sample they have in
  common; nonconsecutive links are disjoint.

`isPlaneChain_familyChain` is the theorem that this family is a `Graph.IsPlaneChain`, stated for
an arbitrary family of centres `c : ℕ → Plane` with two geometric hypotheses — consecutive
centres closer than one radius, nonconsecutive-block centres further apart than two radii.  The
arc enters only in `exists_face_of_notMem_arc`, where `c j = α(j/N)`.

## What is assumed

Three hypotheses, all named in the statements that carry them.

* `SquaresTwoConnected` — **the part of a polygonal overlay lying on the boundary of one of its
  squares is 2-connected.**  That part is the subdivided boundary cycle of an axis-parallel
  square: four sides, cut at finitely many interior points, every cut point a vertex, the four
  corners among the vertices.  It is a cycle, so `Graph.IsLongCycle.isTwoConnected` finishes;
  what a discharger must build is the cyclic order of the cut points along the four sides, for
  which `Schoenflies/SegmentOrder.lean` is the tool.  Nothing about the arc, the chain or the
  outer face enters the statement.
* `Graph.CrosscutExists` and `Graph.CrosscutEncloses` — the two halves of the descent step of
  `lem:outer-chain`, quoted from `Schoenflies/OuterChain.lean` unchanged.  Because the chain is
  built from choices made inside the proof of `exists_face_of_notMem_arc`, they appear there in
  ∀-form: `CrosscutExists` conditioned on `Graph.IsPlaneChain` (which is how a discharger will
  state it) and `CrosscutEncloses` for every point.

## Blueprint

* `segGraph`, `squareGraph`, `familyPieces`, `familyOverlay`, `familySquare`, `familyChain` —
  the construction of the proof of `thm:arc-complement`: "around every sample draw the boundary
  of the axis-parallel square of `ℓ^∞`-radius `δ/4`, and let `Γ_i` be the polygonal overlay
  (`lem:polygonal-overlay`) of the square boundaries associated with `A_i`".
* `familyChain_isTwoConnected` — "it follows inductively from `lem:union-two-connected` that
  `Γ_i` is 2-connected".
* `isPlaneChain_familyChain` — "consecutive graphs `Γ_i, Γ_{i+1}` share the square at their
  common sample.  If `|i-j| ≥ 2`, then `Γ_i` and `Γ_j` are disjoint".
* `outer_of_notMem_closedSquare`, `outerOnPairs_familyChain` — "the graph `Γ_i ∪ Γ_{i+1}` is
  contained in the `ℓ^∞`-square of radius `3d` centered at `a_i` … both `p` and `q` lie outside
  this containing square and hence in the outer face of the pair".
* `notMem_face_of_mem_openSquare` — "if it lies inside, the boundary cycle of that square
  separates it from the outer face of `G`".
* `exists_face_of_notMem_arc` — the whole proof of `thm:arc-complement` up to the last sentence.
* `isConnected_compl_arc`, `exists_simple_poly_compl_arc` — **`thm:arc-complement`**: the
  complement of a simple arc is connected, and any two of its points are joined in it by a
  simple polygonal arc.
-/

open Metric Set unitInterval
open scoped Graph

namespace Schoenflies

/-! ## Part 1: the subgraph of the plane spanned by a set of straight edges -/

/-- **The plane graph spanned by a set of straight edges.**  Its vertices are the ends of
those edges and an edge links its two ends in either order — the shape of
`Schoenflies.overlayGraph`, with the edge list replaced by an arbitrary set.

This exists so that a *part* of one overlay can be spoken about as a graph in its own right
while remaining a subgraph of the whole overlay (`segGraph_mono`).  Building the part as an
overlay of its own source segments would not do: the total overlay cuts those segments at more
points, so a sub-overlay is not a subgraph of it. -/
def segGraph (S : Set Piece) : Graph Plane Piece where
  vertexSet := {v | ∃ P ∈ S, v = P.1 ∨ v = P.2}
  IsLink P x y := P ∈ S ∧ ((x = P.1 ∧ y = P.2) ∨ (x = P.2 ∧ y = P.1))
  edgeSet := S
  isLink_symm := fun _ _ => ⟨fun _ _ h => ⟨h.1, by tauto⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro P x y v w ⟨-, hxy⟩ ⟨-, hvw⟩
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink := by
    intro P
    exact ⟨fun hP => ⟨P.1, P.2, hP, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, hP, _⟩ => hP⟩
  left_mem_of_isLink := by
    rintro P x y ⟨hP, h⟩
    exact ⟨P, hP, by tauto⟩

variable {S T : Set Piece} {P : Piece} {x y v : Plane}

@[simp] theorem segGraph_vertexSet (S : Set Piece) :
    V(segGraph S) = {v | ∃ P ∈ S, v = P.1 ∨ v = P.2} := rfl

@[simp] theorem segGraph_edgeSet (S : Set Piece) : E(segGraph S) = S := rfl

@[simp] theorem segGraph_isLink :
    (segGraph S).IsLink P x y ↔ P ∈ S ∧ ((x = P.1 ∧ y = P.2) ∨ (x = P.2 ∧ y = P.1)) := Iff.rfl

theorem mem_vertexSet_segGraph : v ∈ V(segGraph S) ↔ ∃ P ∈ S, v = P.1 ∨ v = P.2 := Iff.rfl

/-- An end of an edge is a vertex. -/
theorem mem_vertexSet_segGraph_of_end (hP : P ∈ S) (h : v = P.1 ∨ v = P.2) :
    v ∈ V(segGraph S) := ⟨P, hP, h⟩

/-- **More edges, larger graph.**  This is the whole point of `segGraph`: the pieces of the
chain are subgraphs of one ambient overlay by construction. -/
theorem segGraph_mono (h : S ⊆ T) : segGraph S ≤ segGraph T where
  vertexSet_mono := by rintro v ⟨P, hP, hv⟩; exact ⟨P, h hP, hv⟩
  isLink_mono := by rintro P a b ⟨hP, hab⟩; exact ⟨h hP, hab⟩

theorem segGraph_finite (hS : S.Finite) : Graph.Finite (segGraph S) where
  finite_vertexSet := by
    refine Set.Finite.subset ((hS.image (fun P : Piece => P.1)).union
      (hS.image (fun P : Piece => P.2))) ?_
    rintro v ⟨P, hP, rfl | rfl⟩
    exacts [Or.inl ⟨P, hP, rfl⟩, Or.inr ⟨P, hP, rfl⟩]
  finite_edgeSet := hS

/-- **The overlay graph is the graph spanned by its own edge list.**  Definitional, so that a
subset of the overlay pieces spans a subgraph of the overlay with nothing to prove. -/
theorem overlayGraph_eq_segGraph (pieces : List Piece) (points : List Plane) :
    overlayGraph pieces points = segGraph {Q | Q ∈ overlayPieces pieces points} := rfl

/-- What a spanned graph occupies is the union of its segments: every vertex is an end of an
edge, so the vertices add nothing. -/
theorem pointSet_segGraph (S : Set Piece) :
    Graph.pointSet (segGraph S) segmentDrawing = ⋃ P ∈ S, P.seg := by
  ext z
  simp only [Graph.pointSet, mem_union, mem_iUnion, exists_prop, segGraph_vertexSet,
    mem_ofPred_eq, segGraph_edgeSet, edgeArc_segmentDrawing]
  constructor
  · rintro (⟨P, hP, hzP⟩ | ⟨P, hP, hzP⟩)
    · refine ⟨P, hP, ?_⟩
      rcases hzP with rfl | rfl
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    · exact ⟨P, hP, hzP⟩
  · rintro ⟨P, hP, hzP⟩
    exact Or.inr ⟨P, hP, hzP⟩

/-! ## Part 2: the part of an overlay lying on one square

The chain graphs are assembled out of these.  Each is the set of overlay edges whose segment
lies on one small square boundary, spanned by `segGraph` — so it is a subgraph of the *total*
overlay, not an overlay of the four sides of that square alone. -/

/-- **Every point of a source segment lies on an overlay edge inside that source segment.**
`Schoenflies.exists_overlayPiece_end_subset` is the same statement for a *cut* point, with the
edge pinned so as to have that point among its ends; this is the plain covering form, and it is
what makes the part of the overlay on a square occupy the whole of that square's boundary. -/
theorem exists_overlayPiece_mem_subset {pieces : List Piece} {points : List Plane}
    {x : Plane} {P₀ : Piece} (hP₀ : P₀ ∈ pieces) (hx : x ∈ P₀.seg) :
    ∃ Q ∈ overlayPieces pieces points, x ∈ Q.seg ∧ Q.seg ⊆ P₀.seg := by
  -- The pieces of the subdivision of `[P₀]` alone already cover `P₀.seg`.
  have hcov : x ∈ cover (subdivide [P₀] points) := by
    rw [subdivide_cover, cover_cons, cover_nil, union_empty]
    exact hx
  simp only [cover, mem_iUnion, exists_prop] at hcov
  obtain ⟨Q, hQ, hxQ⟩ := hcov
  have hQpieces : Q ∈ subdivide pieces points :=
    subdivide_mono points (by simpa using hP₀) Q hQ
  have hQsub : Q.seg ⊆ P₀.seg := by
    obtain ⟨R, hR, hseg, -⟩ := subdivide_subset [P₀] points Q hQ
    rw [List.mem_singleton] at hR
    exact hR ▸ hseg
  exact ⟨orientPiece Q, mem_overlayPieces.2 ⟨Q, hQpieces, rfl⟩, by rwa [orientPiece_seg],
    by rw [orientPiece_seg]; exact hQsub⟩

variable {pieces : List Piece} {points : List Plane} {c c₁ c₂ : Plane} {r : ℝ}

/-- The edges of an overlay whose segment lies on the boundary of the square of `ℓ^∞`-radius
`r` about `c`. -/
def squareEdges (pieces : List Piece) (points : List Plane) (c : Plane) (r : ℝ) : Set Piece :=
  {Q | Q ∈ overlayPieces pieces points ∧ Q.seg ⊆ frontier (Plane.closedSquare c r)}

/-- **The part of one overlay lying on one square boundary.**  A subgraph of that overlay by
construction (`squareGraph_le`), which is the single-ambient-graph obligation of
`Graph.IsPlaneChain` discharged at the bottom of the tower. -/
def squareGraph (pieces : List Piece) (points : List Plane) (c : Plane) (r : ℝ) :
    Graph Plane Piece :=
  segGraph (squareEdges pieces points c r)

theorem squareEdges_finite : (squareEdges pieces points c r).Finite :=
  (overlayPieces pieces points).finite_toSet.subset fun _ hQ => hQ.1

theorem squareGraph_le : squareGraph pieces points c r ≤ overlayGraph pieces points :=
  segGraph_mono (S := squareEdges pieces points c r) (T := {Q | Q ∈ overlayPieces pieces points})
    fun _ hQ => hQ.1

instance squareGraph_finite : Graph.Finite (squareGraph pieces points c r) :=
  segGraph_finite squareEdges_finite

theorem pointSet_squareGraph_subset :
    Graph.pointSet (squareGraph pieces points c r) segmentDrawing ⊆
      frontier (Plane.closedSquare c r) := by
  rw [squareGraph, pointSet_segGraph]
  exact iUnion₂_subset fun _ hQ => hQ.2

/-- **The part of the overlay on a square occupies the whole square boundary.**  Every point of
the boundary lies on one of the four sides, and the overlay subdivides that side into pieces
that stay inside it. -/
theorem pointSet_squareGraph (hr : 0 ≤ r) (hsub : ∀ P ∈ squarePieces c r, P ∈ pieces) :
    Graph.pointSet (squareGraph pieces points c r) segmentDrawing =
      frontier (Plane.closedSquare c r) := by
  refine subset_antisymm pointSet_squareGraph_subset fun z hz => ?_
  rw [← cover_squarePieces c hr] at hz
  simp only [cover, mem_iUnion, exists_prop] at hz
  obtain ⟨P₀, hP₀, hzP₀⟩ := hz
  obtain ⟨Q, hQ, hzQ, hQsub⟩ := exists_overlayPiece_mem_subset (points := points) (hsub P₀ hP₀) hzP₀
  have hQfr : Q.seg ⊆ frontier (Plane.closedSquare c r) := by
    rw [← cover_squarePieces c hr]
    exact hQsub.trans fun w hw => mem_iUnion₂.2 ⟨P₀, hP₀, hw⟩
  rw [squareGraph, pointSet_segGraph]
  exact mem_iUnion₂.2 ⟨Q, ⟨hQ, hQfr⟩, hzQ⟩

/-- A cut point on a square boundary is a **vertex** of the part of the overlay on that
square.  This is what turns "two nearby squares meet in two points" into the two common
*vertices* that `Graph.IsTwoConnected.union` consumes. -/
theorem mem_vertexSet_squareGraph (hnd : ∀ P ∈ pieces, P.Nondeg) (hr : 0 ≤ r)
    (hsub : ∀ P ∈ squarePieces c r, P ∈ pieces) {z : Plane} (hz : z ∈ points)
    (hzf : z ∈ frontier (Plane.closedSquare c r)) :
    z ∈ V(squareGraph pieces points c r) := by
  rw [← cover_squarePieces c hr] at hzf
  simp only [cover, mem_iUnion, exists_prop] at hzf
  obtain ⟨P₀, hP₀, hzP₀⟩ := hzf
  obtain ⟨Q, hQ, hend, hQsub⟩ :=
    exists_overlayPiece_end_subset (points := points) hnd hz (hsub P₀ hP₀) hzP₀
  have hQfr : Q.seg ⊆ frontier (Plane.closedSquare c r) := by
    rw [← cover_squarePieces c hr]
    exact hQsub.trans fun w hw => mem_iUnion₂.2 ⟨P₀, hP₀, hw⟩
  exact mem_vertexSet_segGraph_of_end ⟨hQ, hQfr⟩ hend

/-- **Two nearby congruent squares contribute two common vertices**, each a vertex of the part
of the overlay lying on its own square.  With equal centres this produces two vertices of one
square, which is how consecutive links of the chain are shown to meet. -/
theorem exists_two_vertices_squareGraph (hnd : ∀ P ∈ pieces, P.Nondeg)
    (hMeets : MeetsAreCut pieces points) (hr : 0 < r) (hd : Plane.supDist c₁ c₂ < r)
    (h₁ : ∀ P ∈ squarePieces c₁ r, P ∈ pieces) (h₂ : ∀ P ∈ squarePieces c₂ r, P ∈ pieces) :
    ∃ a b : Plane, a ≠ b ∧
      a ∈ V(squareGraph pieces points c₁ r) ∧ a ∈ V(squareGraph pieces points c₂ r) ∧
      b ∈ V(squareGraph pieces points c₁ r) ∧ b ∈ V(squareGraph pieces points c₂ r) := by
  obtain ⟨a, b, hab, ha, hb, haf, hbf⟩ :=
    exists_two_cut_points (points := points) hnd hMeets hr hd h₁ h₂
  exact ⟨a, b, hab,
    mem_vertexSet_squareGraph hnd hr.le h₁ ha haf.1,
    mem_vertexSet_squareGraph hnd hr.le h₂ ha haf.2,
    mem_vertexSet_squareGraph hnd hr.le h₁ hb hbf.1,
    mem_vertexSet_squareGraph hnd hr.le h₂ hb hbf.2⟩

/-! ## Part 3: the chain of square boundaries

Everything here is about a family of centres `c : ℕ → Plane` and one radius `r`; the arc enters
only in Part 5, where `c j = α (j / N)`.  Separating the two keeps the single-ambient-graph
bookkeeping free of parametrisation arithmetic. -/

/-- **The one list of source segments**: the four sides of the square of `ℓ^∞`-radius `r`
about each of the centres `c 0, …, c N`.

The whole proof rests on this being *one* list.  A chain link built as the overlay of its own
squares would not be a subgraph of the total overlay, because the total overlay cuts those
segments at the crossings with squares of other links as well. -/
noncomputable def familyPieces (c : ℕ → Plane) (N : ℕ) (r : ℝ) : List Piece :=
  (List.range (N + 1)).flatMap fun j => squarePieces (c j) r

variable {c : ℕ → Plane} {N m i j : ℕ}

theorem mem_familyPieces {P : Piece} :
    P ∈ familyPieces c N r ↔ ∃ j ≤ N, P ∈ squarePieces (c j) r := by
  simp only [familyPieces, List.mem_flatMap, List.mem_range]
  exact ⟨fun ⟨j, hj, hP⟩ => ⟨j, by omega, hP⟩, fun ⟨j, hj, hP⟩ => ⟨j, by omega, hP⟩⟩

theorem squarePieces_subset_familyPieces (hj : j ≤ N) :
    ∀ P ∈ squarePieces (c j) r, P ∈ familyPieces c N r :=
  fun _ hP => mem_familyPieces.2 ⟨j, hj, hP⟩

theorem familyPieces_nondeg (hr : 0 < r) : ∀ P ∈ familyPieces c N r, P.Nondeg := by
  intro P hP
  obtain ⟨j, -, hPj⟩ := mem_familyPieces.1 hP
  exact squarePieces_nondeg (c j) hr P hPj

/-- The cut points of that list, chosen once and for all.  `Schoenflies.exists_cut_points`
produces them existentially; naming them here is what lets every chain link be a subgraph of
*the same* overlay. -/
noncomputable def familyPoints (c : ℕ → Plane) (N : ℕ) (r : ℝ) : List Plane :=
  (exists_cut_points (familyPieces c N r)).choose

theorem familyPoints_endsAreCut : EndsAreCut (familyPieces c N r) (familyPoints c N r) :=
  (exists_cut_points (familyPieces c N r)).choose_spec.1

theorem familyPoints_meetsAreCut : MeetsAreCut (familyPieces c N r) (familyPoints c N r) :=
  (exists_cut_points (familyPieces c N r)).choose_spec.2

/-- **The single ambient plane graph of the whole proof**: the polygonal overlay of every small
square at once (`lem:polygonal-overlay`). -/
noncomputable def familyOverlay (c : ℕ → Plane) (N : ℕ) (r : ℝ) : Graph Plane Piece :=
  overlayGraph (familyPieces c N r) (familyPoints c N r)

/-- The part of the ambient overlay lying on the `j`-th small square. -/
noncomputable def familySquare (c : ℕ → Plane) (N : ℕ) (r : ℝ) (j : ℕ) : Graph Plane Piece :=
  squareGraph (familyPieces c N r) (familyPoints c N r) (c j) r

/-- **The `i`-th link of the chain, `Γ_i`**: the squares at the `m + 1` fine samples
`i·m, …, i·m + m` of the `i`-th coarse subarc.  Consecutive links share the square at the
sample they have in common. -/
noncomputable def familyChain (c : ℕ → Plane) (N m : ℕ) (r : ℝ) (i : ℕ) : Graph Plane Piece :=
  Graph.chainUnion (familySquare c N r) (i * m) m

theorem familySquare_le : familySquare c N r j ≤ familyOverlay c N r := squareGraph_le

instance familySquare_finite : Graph.Finite (familySquare c N r j) := squareGraph_finite

theorem familyChain_le : familyChain c N m r i ≤ familyOverlay c N r :=
  Graph.chainUnion_le fun _ _ _ => familySquare_le

theorem familyChain_finite : (familyChain c N m r i).Finite :=
  Graph.chainUnion_finite fun _ _ _ => familySquare_finite

/-- The drawing of the ambient overlay: every edge is a straight segment. -/
theorem familyOverlay_isDrawing (hr : 0 < r) :
    Graph.IsDrawing (familyOverlay c N r) segmentDrawing :=
  overlayGraph_isDrawing _ _ (familyPieces_nondeg hr) familyPoints_endsAreCut
    familyPoints_meetsAreCut

theorem pointSet_familySquare (hr : 0 < r) (hj : j ≤ N) :
    Graph.pointSet (familySquare c N r j) segmentDrawing =
      frontier (Plane.closedSquare (c j) r) :=
  pointSet_squareGraph hr.le (squarePieces_subset_familyPieces hj)

/-- A point of a chain link lies on one of that link's squares. -/
theorem exists_mem_frontier_of_mem_pointSet_familyChain {z : Plane}
    (hz : z ∈ Graph.pointSet (familyChain c N m r i) segmentDrawing) :
    ∃ j, i * m ≤ j ∧ j ≤ i * m + m ∧ z ∈ frontier (Plane.closedSquare (c j) r) := by
  obtain ⟨p, hp, hp', hzp⟩ := Graph.IsPlaneChain.mem_pointSet_block hz
  exact ⟨p, hp, hp', pointSet_squareGraph_subset hzp⟩

/-- **Assumed**: the part of a polygonal overlay lying on the boundary of one of its squares is
2-connected.

It is the subdivided boundary of an axis-parallel square — four sides, cut at finitely many
points, each cut point a vertex — so it is a cycle, and `Graph.IsLongCycle.isTwoConnected`
finishes.  What a discharging module must build is the cyclic order of the cut points along the
four sides; `Schoenflies/SegmentOrder.lean` is the tool.  Nothing about the arc, the chain or
the outer face enters the statement. -/
def SquaresTwoConnected : Prop :=
  ∀ (pieces : List Piece) (points : List Plane), (∀ P ∈ pieces, P.Nondeg) →
    EndsAreCut pieces points → MeetsAreCut pieces points →
    ∀ (c : Plane) (r : ℝ), 0 < r → (∀ P ∈ squarePieces c r, P ∈ pieces) →
      (squareGraph pieces points c r).IsTwoConnected

theorem familySquare_isTwoConnected (h2c : SquaresTwoConnected) (hr : 0 < r) (hj : j ≤ N) :
    (familySquare c N r j).IsTwoConnected :=
  h2c _ _ (familyPieces_nondeg hr) familyPoints_endsAreCut familyPoints_meetsAreCut _ r hr
    (squarePieces_subset_familyPieces hj)

/-- Two squares whose centres are within one radius contribute two common vertices to the two
parts of the overlay lying on them.  With equal centres this gives two vertices of one square,
which is how consecutive links of the chain are shown to meet. -/
theorem exists_two_vertices_familySquare (hr : 0 < r) {j j' : ℕ} (hj : j ≤ N) (hj' : j' ≤ N)
    (hd : Plane.supDist (c j) (c j') < r) :
    ∃ a b : Plane, a ≠ b ∧ a ∈ V(familySquare c N r j) ∧ a ∈ V(familySquare c N r j') ∧
      b ∈ V(familySquare c N r j) ∧ b ∈ V(familySquare c N r j') :=
  exists_two_vertices_squareGraph (familyPieces_nondeg hr) familyPoints_meetsAreCut hr hd
    (squarePieces_subset_familyPieces hj) (squarePieces_subset_familyPieces hj')

/-- Each link of the chain is 2-connected: consecutive squares in it share two vertices, so
`lem:union-two-connected` applies all the way along. -/
theorem familyChain_isTwoConnected (h2c : SquaresTwoConnected) (hr : 0 < r)
    (hi : i * m + m ≤ N) (hstep : ∀ q < N, Plane.supDist (c q) (c (q + 1)) < r) :
    (familyChain c N m r i).IsTwoConnected :=
  Graph.chainUnion_isTwoConnected (G := familyOverlay c N r)
    (fun _ _ _ => familySquare_le)
    (fun q _ hq' => familySquare_isTwoConnected h2c hr (by omega))
    fun q _ hq' => exists_two_vertices_familySquare hr (by omega) (by omega)
      (hstep q (by omega))

/-! ## Part 4: the chain satisfies `Graph.IsPlaneChain`

This is the obligation `Schoenflies/OuterChain.lean` flagged: every link must be a subgraph of
**one** ambient plane graph with **one** drawing.  It is discharged by construction — every link
is a `Graph.chainUnion` of `familySquare`s, and every `familySquare` is a `segGraph` on a subset
of the edges of the one overlay `familyOverlay c N r`. -/

/-- **The chain of square boundaries is a plane chain.**

The two geometric hypotheses are the blueprint's: consecutive centres are closer than one square
radius (`hstep`), and centres belonging to nonconsecutive links are more than two radii apart
(`hfar`).  Everything else — one ambient graph, one drawing, finiteness, polygonality — is
discharged by the construction. -/
theorem isPlaneChain_familyChain {n : ℕ} (h2c : SquaresTwoConnected) (hr : 0 < r)
    (hn : 2 ≤ n) (hN : n * m + m ≤ N)
    (hstep : ∀ q < N, Plane.supDist (c q) (c (q + 1)) < r)
    (hfar : ∀ p q, p ≤ n → q ≤ n → p + 1 < q →
      ∀ j, p * m ≤ j → j ≤ p * m + m → ∀ j', q * m ≤ j' → j' ≤ q * m + m →
        2 * r < Plane.supDist (c j) (c j')) :
    Graph.IsPlaneChain (familyChain c N m r) segmentDrawing (familyOverlay c N r) n := by
  -- Every index the chain uses is one of the `N + 1` centres.
  have hblock : ∀ p ≤ n, p * m + m ≤ N := by
    intro p hp
    have : p * m ≤ n * m := Nat.mul_le_mul_right _ hp
    omega
  refine ⟨hn, fun _ _ => familyChain_le, familyOverlay_isDrawing hr, ?_,
    fun _ _ => familyChain_finite, ?_, ?_, ?_⟩
  · -- Every edge of the overlay is drawn as a straight segment.
    intro g _
    rw [edgeArc_segmentDrawing]
    exact isPolygonal_segment g.1 g.2
  · exact fun p hp => familyChain_isTwoConnected h2c hr (hblock p hp) hstep
  · -- Consecutive links share the square at the sample they have in common.
    intro p hp
    have hpm : (p + 1) * m = p * m + m := by ring
    have hjN : p * m + m ≤ N := hblock p (by omega)
    obtain ⟨a, b, hab, ha, -, hb, -⟩ :=
      exists_two_vertices_familySquare (c := c) hr hjN hjN
        (by rw [Plane.supDist_self]; exact hr)
    -- The shared square is a member of both blocks.
    have hle₁ : familySquare c N r (p * m + m) ≤ familyChain c N m r p :=
      Graph.le_chainUnion (G := familyOverlay c N r) (fun _ _ _ => familySquare_le)
        (by omega) (by omega)
    have hle₂ : familySquare c N r (p * m + m) ≤ familyChain c N m r (p + 1) :=
      Graph.le_chainUnion (G := familyOverlay c N r) (fun _ _ _ => familySquare_le)
        (by omega) (by omega)
    exact ⟨a, b, hab, hle₁.vertexSet_mono ha, hle₂.vertexSet_mono ha,
      hle₁.vertexSet_mono hb, hle₂.vertexSet_mono hb⟩
  · -- Nonconsecutive links are disjoint: a common point would put two far-apart centres within
    -- two radii of each other.
    intro p q hp hq hpq
    rw [Set.disjoint_left]
    intro z hz hz'
    obtain ⟨j, hj, hj', hzj⟩ := exists_mem_frontier_of_mem_pointSet_familyChain hz
    obtain ⟨k, hk, hk', hzk⟩ := exists_mem_frontier_of_mem_pointSet_familyChain hz'
    rw [Plane.frontier_closedSquare, mem_ofPred_eq] at hzj hzk
    have htri := Plane.supDist_triangle (c j) z (c k)
    rw [Plane.supDist_comm (c j) z] at htri
    exact absurd (hfar p q hp hq hpq j hj hj' k hk hk') (by rw [hzj, hzk] at htri; linarith)

/-! ## Part 5: the outer face of the chain

Two plane facts, both general, and then the hypothesis of `lem:outer-chain` on consecutive
pairs. -/

/-- **The outside of a square containing the whole drawing lies in one unbounded face.**
`Graph.beyondSquare_subset_face` is this statement for a square centred at the origin; the
chain argument needs it about a square centred at a sample of the arc, and the connectedness of
the outside of an arbitrary square is `Plane.isConnected_compl_closedSquare`. -/
theorem outer_of_notMem_closedSquare {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane}
    {c₀ : Plane} {R : ℝ} (hsub : Graph.pointSet G drawing ⊆ Plane.closedSquare c₀ R)
    {base : Plane} (hbase : base ∉ Plane.closedSquare c₀ R) :
    base ∈ Graph.exterior G drawing ∧ ¬ Bornology.IsBounded (Graph.face G drawing base) := by
  refine ⟨fun h => hbase (hsub h), fun hb => ?_⟩
  have hsub' : (Plane.closedSquare c₀ R)ᶜ ⊆ Graph.face G drawing base :=
    (Plane.isConnected_compl_closedSquare c₀ R).isPreconnected.subset_connectedComponentIn
      hbase (compl_subset_compl.2 hsub)
  exact Plane.not_isBounded_compl_closedSquare c₀ R (hb.subset hsub')

/-- The complement of a square's boundary has the open square as one whole component. -/
theorem connectedComponentIn_compl_frontier_closedSquare {c₀ : Plane} {R : ℝ} {z : Plane}
    (hz : z ∈ Plane.openSquare c₀ R) :
    connectedComponentIn (frontier (Plane.closedSquare c₀ R))ᶜ z = Plane.openSquare c₀ R :=
  Plane.connectedComponentIn_eq_of_frontier_disjoint (Plane.isOpen_openSquare c₀ R)
    (Plane.convex_openSquare c₀ R).isPreconnected
    (by rw [Plane.compl_frontier_closedSquare]; exact subset_union_left)
    (by
      rw [eq_empty_iff_forall_notMem]
      exact fun w hw => hw.2 (Plane.frontier_openSquare_subset c₀ R hw.1))
    hz

/-- **"If it lies inside, the boundary cycle of that square separates it from the outer
face."**  A point strictly inside a square whose boundary the drawing carries is not in any
unbounded face: the face would be a connected subset of the complement of that boundary meeting
the inside, hence inside, hence bounded. -/
theorem notMem_face_of_mem_openSquare {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane}
    {c₀ : Plane} {R : ℝ} (hfr : frontier (Plane.closedSquare c₀ R) ⊆ Graph.pointSet G drawing)
    {base z : Plane} (hb : ¬ Bornology.IsBounded (Graph.face G drawing base))
    (hz : z ∈ Plane.openSquare c₀ R) : z ∉ Graph.face G drawing base := by
  intro hmem
  have hsub : Graph.face G drawing base ⊆ (frontier (Plane.closedSquare c₀ R))ᶜ :=
    fun w hw hw' => Graph.face_subset_exterior _ _ _ hw (hfr hw')
  have hcomp : Graph.face G drawing base ⊆
      connectedComponentIn (frontier (Plane.closedSquare c₀ R))ᶜ z :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn hmem hsub
  rw [connectedComponentIn_compl_frontier_closedSquare hz] at hcomp
  exact hb ((Plane.isBounded_closedSquare c₀ R).subset
    (hcomp.trans fun w hw => show Plane.supDist w c₀ ≤ R from le_of_lt hw))

/-- **The hypothesis of `lem:outer-chain` on consecutive pairs.**  Every consecutive pair of
links is contained in one square of radius `R` about the pair's first centre, and `x` is outside
that square. -/
theorem outerOnPairs_familyChain {n : ℕ} {R : ℝ} {x : Plane}
    (hcontain : ∀ p, p + 1 ≤ n → ∀ j, p * m ≤ j → j ≤ p * m + m + m →
      Plane.supDist (c j) (c (p * m)) + r ≤ R)
    (hx : ∀ p, p + 1 ≤ n → R < Plane.supDist x (c (p * m))) :
    Graph.OuterOnPairs (familyChain c N m r) segmentDrawing n x := by
  intro p hp
  refine outer_of_notMem_closedSquare (c₀ := c (p * m)) (R := R) ?_ ?_
  · -- Every point of either link is within `r` of one of the centres of the pair.
    intro z hz
    rw [Graph.chainUnion_one, Graph.pointSet_union] at hz
    have key : ∀ i, p ≤ i → i ≤ p + 1 →
        z ∈ Graph.pointSet (familyChain c N m r i) segmentDrawing →
        z ∈ Plane.closedSquare (c (p * m)) R := by
      intro i hi hi' hzi
      obtain ⟨j, hj, hj', hzj⟩ := exists_mem_frontier_of_mem_pointSet_familyChain hzi
      rw [Plane.frontier_closedSquare, mem_ofPred_eq] at hzj
      have hjlo : p * m ≤ j := le_trans (Nat.mul_le_mul_right _ hi) hj
      have hjhi : j ≤ p * m + m + m := by
        have : i * m ≤ (p + 1) * m := Nat.mul_le_mul_right _ hi'
        have hpm : (p + 1) * m = p * m + m := by ring
        omega
      have htri := Plane.supDist_triangle z (c j) (c (p * m))
      have := hcontain p hp j hjlo hjhi
      exact show Plane.supDist z (c (p * m)) ≤ R by rw [hzj] at htri; linarith
    rcases hz with hz | hz
    · exact key p le_rfl (by omega) hz
    · exact key (p + 1) (by omega) le_rfl hz
  · exact fun hmem => absurd (hx p hp) (not_lt.2 hmem)

/-- **`lem:outer-chain`, applied to the chain of squares.**  Stated with the two halves of the
descent step exactly as `Schoenflies/OuterChain.lean` defines them and for *this* chain, so that
a discharger's terms substitute here with nothing to adapt. -/
theorem outer_face_familyChain {n : ℕ} {x : Plane}
    (hchain : Graph.IsPlaneChain (familyChain c N m r) segmentDrawing (familyOverlay c N r) n)
    (hout : Graph.OuterOnPairs (familyChain c N m r) segmentDrawing n x) :
    x ∈ Graph.exterior (Graph.chainUnion (familyChain c N m r) 0 n) segmentDrawing ∧
      ¬ Bornology.IsBounded
        (Graph.face (Graph.chainUnion (familyChain c N m r) 0 n) segmentDrawing x) :=
  hchain.outer_chain' hout

/-! ## Part 6: from the Euclidean distance to the sup distance

The only place the two metrics have to be compared. `‖·‖ ≤ √2‖·‖∞` and `√2 < 2`, so half the
Euclidean distance is a *strict* lower bound for the sup distance — which is what turns the
blueprint's separation constants into square radii. -/

theorem lt_supDist_of_le_dist {x y : Plane} {t : ℝ} (ht : 0 < t) (h : t ≤ dist x y) :
    t / 2 < Plane.supDist x y := by
  have h2 : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hs0 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hle : dist x y ≤ Real.sqrt 2 * Plane.supDist x y := by
    rw [dist_eq_norm]
    exact Plane.norm_le_sqrt_two_mul_supNorm _
  have hsd : 0 < Plane.supDist x y := by nlinarith
  nlinarith

/-- The block of fine samples belonging to one coarse cell lies in that coarse cell. -/
theorem sample_mem_Icc_of_block {K m j p : ℕ} (hm : 0 < m) (h₁ : p * m ≤ j)
    (h₂ : j ≤ (p + 1) * m) : sample (K * m) j ∈ Icc (sample K p) (sample K (p + 1)) := by
  refine ⟨?_, ?_⟩
  · rw [← sample_mul (k := K) (i := p) hm]; exact sample_mono h₁
  · rw [← sample_mul (k := K) (i := p + 1) hm]; exact sample_mono h₂

/-- Every index below `(n+1)·m` belongs to one of the `n + 1` blocks of length `m`. -/
theorem exists_block_index {j m n : ℕ} (hj : j ≤ (n + 1) * m) :
    ∃ i ≤ n, i * m ≤ j ∧ j ≤ i * m + m := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp, by simpa using hj⟩
  | succ n ih =>
    by_cases h : j ≤ (n + 1) * m
    · obtain ⟨i, hi, h₁, h₂⟩ := ih h
      exact ⟨i, Nat.le_succ_of_le hi, h₁, h₂⟩
    · exact ⟨n + 1, le_rfl, (not_le.1 h).le,
        le_trans hj (le_of_eq (by ring))⟩

/-! ## Part 7: `thm:arc-complement`

The blueprint's proof, in its own order.  The two hypotheses `hce` and `hcen` are the two halves
of the descent step of `lem:outer-chain`, quoted verbatim from `Schoenflies/OuterChain.lean`;
`h2c` is the 2-connectivity of one subdivided square, discussed at `SquaresTwoConnected`. -/

/-- **The heart of `thm:arc-complement`**: two points off a simple arc lie in a common open
connected set missing the arc — the outer face of the chain of small squares along the arc. -/
theorem exists_face_of_notMem_arc {A : Set Plane} (hA : IsArc A) (h2c : SquaresTwoConnected)
    {u w : Plane} (hu : u ∉ A) (hw : w ∉ A) :
    ∃ F : Set Plane, IsOpen F ∧ IsConnected F ∧ u ∈ F ∧ w ∈ F ∧ Disjoint F A := by
  obtain ⟨α, hα, hinj, rfl⟩ := hA
  have hAc : IsCompact (α '' I) := isCompact_image_of_subset_I hα subset_rfl isCompact_I.isClosed
  -- **Step 1.** `d > 0` with both points at sup-distance more than `4d` from the arc.
  have hpair : IsCompact ({u, w} : Set Plane) :=
    ((Set.finite_singleton w).insert u).isCompact
  have hdisj : Disjoint ({u, w} : Set Plane) (α '' I) := by
    rw [Set.disjoint_left]
    intro z hz hzA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    exacts [hu hzA, hw hzA]
  obtain ⟨ρ, hρ, hbound⟩ := Plane.exists_dist_pos hpair hAc hdisj
  set d : ℝ := ρ / 8 with hd_def
  have hd : 0 < d := by rw [hd_def]; linarith
  have hfar4 : ∀ z ∈ ({u, w} : Set Plane), ∀ y ∈ α '' I, 4 * d < Plane.supDist z y := by
    intro z hz y hy
    have hlt := lt_supDist_of_le_dist hρ (hbound z hz y hy)
    rw [hd_def]; linarith
  -- **Step 2.** The coarse partition, into `K = 3·m₁ ≥ 3` cells of diameter less than `d`.
  obtain ⟨m₁, hm₁, hmesh₁⟩ := exists_mesh hα hd 3 (by norm_num)
  obtain ⟨n, hK⟩ : ∃ n, 3 * m₁ = n + 1 := ⟨3 * m₁ - 1, by omega⟩
  have hn : 2 ≤ n := by omega
  rw [hK] at hmesh₁
  -- **Step 3.** `δ = min(d, d')`, the second the separation of nonadjacent coarse subarcs.
  obtain ⟨ρ', hρ', hsep⟩ := exists_pos_dist_nonadjacent hα hinj (n := n + 1)
  set δ : ℝ := min d ρ' with hδ_def
  have hδ : 0 < δ := lt_min hd hρ'
  have hδd : δ ≤ d := min_le_left _ _
  have hδρ : δ ≤ ρ' := min_le_right _ _
  -- **Step 4.** The fine partition, refining the coarse one, of mesh less than `δ/4`.
  obtain ⟨m, hm, hmesh₂⟩ := exists_mesh hα (by linarith : (0 : ℝ) < δ / 4) (n + 1) (by omega)
  -- **Step 5.** The squares of radius `δ/4` about the fine samples, overlaid all at once.
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Plane, ∀ j, c j = α (sample ((n + 1) * m) j) := ⟨_, fun _ => rfl⟩
  set r : ℝ := δ / 4 with hr_def
  have hr : 0 < r := by rw [hr_def]; linarith
  -- Consecutive centres are closer than one radius.
  have hstep : ∀ q < (n + 1) * m, Plane.supDist (c q) (c (q + 1)) < r := by
    intro q hq
    have hmem : sample ((n + 1) * m) (q + 1) ∈
        Icc (sample ((n + 1) * m) q) (sample ((n + 1) * m) (q + 1)) :=
      ⟨sample_mono (Nat.le_succ q), le_rfl⟩
    have hlt := hmesh₂ q hq _ hmem
    rw [Plane.supDist_comm, hc, hc]
    exact lt_of_le_of_lt (Plane.supDist_eq_dist_le _ _) hlt
  -- A fine sample of the `p`-th block lies on the `p`-th coarse subarc.
  have hcell : ∀ p j, p * m ≤ j → j ≤ p * m + m → c j ∈ subarcCell α (n + 1) p := by
    intro p j h₁ h₂
    refine ⟨sample ((n + 1) * m) j, sample_mem_Icc_of_block hm h₁ ?_, (hc j).symm⟩
    calc j ≤ p * m + m := h₂
      _ = (p + 1) * m := by ring
  -- Centres of nonconsecutive links are more than two radii apart.
  have hfarblock : ∀ p q, p ≤ n → q ≤ n → p + 1 < q →
      ∀ j, p * m ≤ j → j ≤ p * m + m → ∀ j', q * m ≤ j' → j' ≤ q * m + m →
        2 * r < Plane.supDist (c j) (c j') := by
    intro p q hp hq hpq j hj hj' k hk hk'
    have hdist := hsep p (by omega) q (by omega) (by omega) _ (hcell p j hj hj')
      _ (hcell q k hk hk')
    have hlt := lt_supDist_of_le_dist hρ' hdist
    rw [hr_def]; linarith
  -- **Step 6.** The chain is a plane chain.
  have hchain := isPlaneChain_familyChain (c := c) (N := (n + 1) * m) (m := m) (r := r) (n := n)
    h2c hr hn (le_of_eq (by ring)) hstep hfarblock
  -- **Step 7.** Each consecutive pair sits in the square of radius `3d` about its first centre.
  have hcpm : ∀ p, c (p * m) = α (sample (n + 1) p) := fun p => by
    rw [hc, sample_mul (k := n + 1) hm]
  have hnear : ∀ p, p + 1 ≤ n → ∀ j, p * m ≤ j → j ≤ p * m + m + m →
      Plane.supDist (c j) (c (p * m)) < 2 * d := by
    intro p hp j h₁ h₂
    -- Membership of a fine sample in a coarse cell, as a distance bound from its base point.
    have base : ∀ q, q < n + 1 → ∀ k, q * m ≤ k → k ≤ q * m + m →
        Plane.supDist (c k) (α (sample (n + 1) q)) < d := by
      intro q hq k hk hk'
      have hmem : sample ((n + 1) * m) k ∈ Icc (sample (n + 1) q) (sample (n + 1) (q + 1)) :=
        sample_mem_Icc_of_block hm hk (by calc k ≤ q * m + m := hk'
          _ = (q + 1) * m := by ring)
      have hlt := hmesh₁ q hq _ hmem
      rw [hc]
      exact lt_of_le_of_lt (Plane.supDist_eq_dist_le _ _) hlt
    by_cases hcase : j ≤ p * m + m
    · have := base p (by omega) j h₁ hcase
      rw [hcpm]; linarith
    · -- `j` is in the next block: go through the shared sample `α(t_{p+1})`.
      have h₁' : (p + 1) * m ≤ j := by
        have : (p + 1) * m = p * m + m := by ring
        omega
      have h₂' : j ≤ (p + 1) * m + m := by
        have : (p + 1) * m = p * m + m := by ring
        omega
      have hA' := base (p + 1) (by omega) j h₁' h₂'
      -- The two consecutive coarse samples are themselves within `d`.
      have hB' : Plane.supDist (α (sample (n + 1) (p + 1))) (α (sample (n + 1) p)) < d := by
        have hmem : sample (n + 1) (p + 1) ∈
            Icc (sample (n + 1) p) (sample (n + 1) (p + 1)) :=
          ⟨sample_mono (Nat.le_succ p), le_rfl⟩
        exact lt_of_le_of_lt (Plane.supDist_eq_dist_le _ _) (hmesh₁ p (by omega) _ hmem)
      have htri := Plane.supDist_triangle (c j) (α (sample (n + 1) (p + 1))) (c (p * m))
      rw [hcpm] at htri ⊢
      linarith
  have hcontain : ∀ p, p + 1 ≤ n → ∀ j, p * m ≤ j → j ≤ p * m + m + m →
      Plane.supDist (c j) (c (p * m)) + r ≤ 3 * d := by
    intro p hp j h₁ h₂
    have := hnear p hp j h₁ h₂
    rw [hr_def]; linarith
  have hxfar : ∀ z ∈ ({u, w} : Set Plane), ∀ p, p + 1 ≤ n →
      3 * d < Plane.supDist z (c (p * m)) := by
    intro z hz p hp
    have hmemA : c (p * m) ∈ α '' I :=
      ⟨sample (n + 1) p, sample_mem_I (by omega), (hcpm p).symm⟩
    have := hfar4 z hz _ hmemA
    linarith
  -- **Step 8.** `lem:outer-chain`.
  have hmemu : u ∈ ({u, w} : Set Plane) := Or.inl rfl
  have hmemw : w ∈ ({u, w} : Set Plane) := Or.inr rfl
  have houtu := outer_face_familyChain hchain
    (outerOnPairs_familyChain hcontain (hxfar u hmemu))
  have houtw := outer_face_familyChain hchain
    (outerOnPairs_familyChain hcontain (hxfar w hmemw))
  have : (Graph.chainUnion (familyChain c ((n + 1) * m) m r) 0 n).Finite :=
    hchain.block_finite (i := 0) (m := n) (by omega)
  have hdraw : Graph.IsDrawing (Graph.chainUnion (familyChain c ((n + 1) * m) m r) 0 n)
      segmentDrawing := hchain.block_isDrawing (by omega)
  have hface := Graph.unbounded_face_unique hdraw houtw.2 houtu.2
  -- **Step 9.** The outer face misses the arc.
  have hmiss : Disjoint (Graph.face (Graph.chainUnion (familyChain c ((n + 1) * m) m r) 0 n)
      segmentDrawing u) (α '' I) := by
    rw [Set.disjoint_right]
    intro z hz hzF
    obtain ⟨j, hjr, hzj⟩ := Set.mem_iUnion₂.1
      (image_subset_iUnion_closedSquare (α := α) (n := (n + 1) * m) (by positivity) hmesh₂ hz)
    rw [Finset.mem_range] at hjr
    -- The `j`-th square belongs to one link of the chain, hence to the whole chain.
    obtain ⟨i, hi, h₁, h₂⟩ := exists_block_index (j := j) (n := n) (m := m) (by omega)
    have hle₁ : familySquare c ((n + 1) * m) r j ≤ familyChain c ((n + 1) * m) m r i :=
      Graph.le_chainUnion (G := familyOverlay c ((n + 1) * m) r)
        (fun _ _ _ => familySquare_le) h₁ h₂
    have hle₂ : familyChain c ((n + 1) * m) m r i ≤
        Graph.chainUnion (familyChain c ((n + 1) * m) m r) 0 n :=
      Graph.le_chainUnion (G := familyOverlay c ((n + 1) * m) r)
        (fun _ _ _ => familyChain_le) (Nat.zero_le _) (by omega)
    have hfrsub : frontier (Plane.closedSquare (c j) r) ⊆
        Graph.pointSet (Graph.chainUnion (familyChain c ((n + 1) * m) m r) 0 n) segmentDrawing := by
      rw [← pointSet_familySquare (c := c) hr (le_of_lt hjr)]
      exact Graph.pointSet_mono (hle₁.trans hle₂)
    have hzj' : Plane.supDist z (c j) ≤ r := by rw [hc]; exact hzj
    rcases lt_or_eq_of_le hzj' with hlt | heq
    · exact notMem_face_of_mem_openSquare hfrsub houtu.2 hlt hzF
    · exact (Graph.face_subset_exterior _ _ _ hzF)
        (hfrsub (by rw [Plane.frontier_closedSquare]; exact heq))
  exact ⟨_, hdraw.isOpen_face u, Graph.isConnected_face houtu.1, Graph.mem_face houtu.1,
    hface ▸ Graph.mem_face houtw.1, hmiss⟩

/-- **`thm:arc-complement`, the polygonal half.**  Two distinct points off a simple arc are
joined, off the arc, by a *simple polygonal* arc.  This is the form `lem:accessible-dense`
consumes; the joining is `lem:polygonal-connected` inside the outer face. -/
theorem exists_simple_poly_compl_arc {A : Set Plane} (hA : IsArc A) (h2c : SquaresTwoConnected)
    {u w : Plane} (huw : u ≠ w) (hu : u ∉ A) (hw : w ∉ A) :
    ∃ P : Set Plane, IsPolygonal P ∧ IsArcBetween P u w ∧ P ⊆ Aᶜ := by
  obtain ⟨F, hFopen, hFconn, huF, hwF, hFA⟩ := exists_face_of_notMem_arc hA h2c hu hw
  obtain ⟨P, hPpoly, hParc, hPsub⟩ :=
    exists_simple_arc_of_polyAccessible hFopen hFconn.isPreconnected huw
      (polyAccessible_of_mem huF) (polyAccessible_of_mem hwF)
  refine ⟨P, hPpoly, hParc, fun z hz => ?_⟩
  by_cases hzuw : z = u ∨ z = w
  · rcases hzuw with rfl | rfl
    exacts [hu, hw]
  · exact Set.disjoint_left.1 hFA (hPsub ⟨hz, by simpa using hzuw⟩)

/-- **`thm:arc-complement`.**  The complement of a simple arc in the plane is connected. -/
theorem isConnected_compl_arc {A : Set Plane} (hA : IsArc A) (h2c : SquaresTwoConnected) :
    IsConnected Aᶜ := by
  refine ⟨?_, isPreconnected_of_forall_pair fun z hz y hy => ?_⟩
  · -- An arc is compact, so it misses the outside of a large square.
    obtain ⟨s, -, hs⟩ := Plane.exists_closedSquare_of_isBounded hA.isCompact.isBounded
    obtain ⟨t, ht⟩ := (Plane.isConnected_beyondSquare s).nonempty
    rw [Plane.beyondSquare_eq_compl] at ht
    exact ⟨t, fun htA => ht (hs htA)⟩
  · obtain ⟨F, -, hFconn, hzF, hyF, hFA⟩ := exists_face_of_notMem_arc hA h2c hz hy
    exact ⟨F, fun v hv => Set.disjoint_left.1 hFA hv, hzF, hyF, hFconn.isPreconnected⟩

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/ArcComplement.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/SquareCycle.lean ======
section


/-!
# The subdivided boundary of a square is a cycle

`Schoenflies.SquaresTwoConnected`, the last hypothesis between this library and
`thm:jordan`, discharged.

## What has to be built

`Schoenflies.squareGraph pieces points c r` is the part of a polygonal overlay lying on the
boundary of the axis-parallel square of `ℓ^∞`-radius `r` about `c`, when the four sides of that
square are among the overlay's source segments.  It is the subdivided boundary of the square,
so it is a cycle, and `Graph.IsLongCycle.isTwoConnected` finishes.  What is missing on `main`
is the **cyclic order** of the cut points: the graph is presented as a set of edges, with
nothing saying which edge follows which.

## The route

One real-valued coordinate does the whole of it.  `Schoenflies.sqCoord c r` is the *perimeter
coordinate*: the distance travelled from the north-east corner going counterclockwise round the
boundary, a number in `[0, 8r)`.  It is affine on each side, and it is the ordering tool of
`Schoenflies/SegmentOrder.lean` — distance from the side's first corner — with an offset.

* `Graph.IsIncWalk` is a walk along which a chosen real function strictly increases.  Such a
  walk is automatically a **path** (`Graph.IsIncWalk.isPath`): the freshness clause of
  `Graph.IsPath` says the vertex a step departs from is not visited later, and a vertex visited
  later has a strictly larger value.  This is the only place where "the cut points are in
  order" is turned into a combinatorial statement, and it replaces every argument about
  distinctness of vertices.
* `Schoenflies.exists_incWalk_of_chain` is the one-dimensional heart: a finite family of
  nondegenerate segments inside one ambient segment `[a, b]`, with pairwise disjoint interiors,
  with every end of every one of them interior to none of them, and covering `[a, b]`, is a
  **chain** from `a` to `b` — an `IsIncWalk` for the coordinate `dist a ·` whose edge list is
  exactly the family.  The induction is on the number of segments, and the step is
  `Schoenflies.exists_next_piece`: the piece leaving the current point is the one covering a
  point just beyond it, "just" being measured by the least end-coordinate strictly ahead.
* The four sides are chained separately and concatenated.  The concatenation is a closed walk
  at the north-east corner, so its last edge is split off (`Graph.IsIncWalk.split_last`) and
  becomes the distinguished edge of `Graph.IsCycleThrough`.

## Blueprint

* `Schoenflies.squaresTwoConnected` — the hypothesis `Schoenflies.SquaresTwoConnected` of
  `thm:arc-complement`, discharged.  In the blueprint this is the unstated step of
  "it follows inductively from `lem:union-two-connected` that `Γ_i` is 2-connected": the
  induction starts from one subdivided square boundary, and that it is a cycle is taken for
  granted there.
* `Schoenflies.exists_isLongCycle_squareGraph` — the cycle itself, with the clause that makes
  it usable: the cycle graph **is** `squareGraph`, not merely a subgraph of it.  A consumer
  wanting the boundary cycle of a square as an object, rather than 2-connectedness, takes it
  from here.
* `Schoenflies.exists_incWalk_insideEdges` — the subdivision of one source segment of a
  polygonal overlay, as a **path**.  `Schoenflies/SquareMeshConnected.lean` names exactly this
  as the theorem missing from `main` that blocks `prop:anchored-square-mesh` from being carried
  over to `Schoenflies.squareMesh`.  Its own ground is `Schoenflies.exists_incWalk_of_chain`,
  which knows nothing about overlays either.
* `Graph.IsIncWalk` — no blueprint statement; it is the device that makes
  `lem:polygonal-overlay`'s cut points into an ordered cycle.
-/

open Metric Set
open scoped Graph

/-! ## Part 1: a walk along which a real function increases -/

namespace Graph

variable {α β : Type*} {G H : Graph α β} {f g : α → ℝ} {u v w x : α} {e : β}
  {W W₁ W₂ : List β}

/-- **A walk along which `f` strictly increases.**  The point of the definition is
`Graph.IsIncWalk.isPath`: a walk that cannot come back is a path, and no argument about the
distinctness of the vertices has to be made anywhere else. -/
inductive IsIncWalk (G : Graph α β) (f : α → ℝ) : α → List β → α → Prop
  /-- The empty walk, at a vertex of the graph. -/
  | nil {x : α} (hx : x ∈ V(G)) : G.IsIncWalk f x [] x
  /-- A step to a vertex of strictly larger value, followed by an increasing walk. -/
  | cons {u w v : α} {e : β} {W : List β} (hl : G.IsLink e u w) (hf : f u < f w)
      (hW : G.IsIncWalk f w W v) : G.IsIncWalk f u (e :: W) v

namespace IsIncWalk

theorem isWalk (h : G.IsIncWalk f u W v) : G.IsWalk u W v := by
  induction h with
  | nil hx => exact .nil hx
  | cons hl _ _ ih => exact .cons hl ih

/-- Every vertex the walk visits has value at least the source's. -/
theorem source_le (h : G.IsIncWalk f u W v) : ∀ x ∈ G.walkVertices u W, f u ≤ f x := by
  induction h with
  | nil hy =>
    intro x hx
    rw [walkVertices_nil, mem_singleton_iff] at hx
    exact le_of_eq (by rw [hx])
  | @cons u w v e W hl hf _ ih =>
    intro x hx
    rcases mem_walkVertices_cons hl hx with rfl | hx'
    · exact le_rfl
    · exact hf.le.trans (ih x hx')

/-- And at most the target's. -/
theorem le_target (h : G.IsIncWalk f u W v) : ∀ x ∈ G.walkVertices u W, f x ≤ f v := by
  induction h with
  | nil hy =>
    intro x hx
    rw [walkVertices_nil, mem_singleton_iff] at hx
    exact le_of_eq (by rw [hx])
  | @cons u w v e W hl hf hW ih =>
    intro x hx
    rcases mem_walkVertices_cons hl hx with rfl | hx'
    · exact hf.le.trans (ih w mem_walkVertices_self)
    · exact ih x hx'

/-- **An increasing walk is a path.**  The vertex a step departs from has a strictly smaller
value than everything the rest of the walk visits, so it is not among them. -/
theorem isPath (h : G.IsIncWalk f u W v) : G.IsPath u W v := by
  induction h with
  | nil hx => exact .nil hx
  | @cons u w v e W hl hf hW ih =>
    refine .cons hl ih fun hmem => ?_
    exact absurd (hW.source_le u hmem) (not_le.2 hf)

theorem mono (hHG : H ≤ G) (h : H.IsIncWalk f u W v) : G.IsIncWalk f u W v := by
  induction h with
  | nil hx => exact .nil (hHG.vertexSet_mono hx)
  | cons hl hf _ ih => exact .cons (hl.mono hHG) hf ih

theorem append (h₁ : G.IsIncWalk f u W₁ w) (h₂ : G.IsIncWalk f w W₂ v) :
    G.IsIncWalk f u (W₁ ++ W₂) v := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hl hf _ ih => exact .cons hl hf (ih h₂)

/-- The function may be replaced by any function agreeing with it on the visited vertices. -/
theorem congr_walkVertices (h : G.IsIncWalk f u W v)
    (hfg : ∀ x ∈ G.walkVertices u W, f x = g x) : G.IsIncWalk g u W v := by
  induction h with
  | nil hx => exact .nil hx
  | @cons u w v e W hl hf hW ih =>
    refine .cons hl ?_ (ih fun x hx => hfg x (mem_walkVertices_cons_of_mem hl hx))
    rw [← hfg u mem_walkVertices_self,
      ← hfg w (mem_walkVertices_cons_of_mem hl mem_walkVertices_self)]
    exact hf

/-- Shifting the function by a constant changes nothing.  Each side of the square carries the
distance from its own first corner; the shifts are what glue the four into one coordinate. -/
theorem const_add (h : G.IsIncWalk f u W v) (t : ℝ) :
    G.IsIncWalk (fun x => t + f x) u W v := by
  induction h with
  | nil hx => exact .nil hx
  | cons hl hf _ ih => exact .cons hl (by linarith) ih

/-- An increasing walk from a vertex to itself is empty. -/
theorem eq_nil_of_eq (h : G.IsIncWalk f u W u) : W = [] := h.isPath.eq_nil_of_eq

/-- **Splitting off the last step.**  An increasing walk between distinct vertices has a last
edge, and what precedes it is again an increasing walk.  This is what turns the closed walk
round the square into the edge plus detour that `Graph.IsCycleThrough` asks for. -/
theorem split_last (h : G.IsIncWalk f u W v) (huv : u ≠ v) :
    ∃ (W' : List β) (e : β) (z : α), W = W' ++ [e] ∧ G.IsIncWalk f u W' z ∧
      G.IsLink e z v ∧ f z < f v := by
  induction h with
  | nil hx => exact absurd rfl huv
  | @cons u w v e W hl hf hW ih =>
    by_cases hwv : w = v
    · subst hwv
      obtain rfl : W = [] := hW.eq_nil_of_eq
      exact ⟨[], e, u, by simp, .nil hl.left_mem, hl, hf⟩
    · obtain ⟨W', e', z, rfl, h₁, h₂, h₃⟩ := ih hwv
      exact ⟨e :: W', e', z, by simp, .cons hl hf h₁, h₂, h₃⟩

end IsIncWalk

end Graph

/-! ## Part 2: a tiling of one segment is a chain

Everything here happens along a single ambient segment `[a, b]`, and the coordinate is the one
`Schoenflies/SegmentOrder.lean` supplies: the distance from `a`.  A finite family of
nondegenerate pieces inside `[a, b]`, with disjoint interiors, no end interior to any of them,
and covering the part of `[a, b]` ahead of the current point, is walked through from the current
point to `b`, one piece at a time, in increasing distance from `a`. -/

namespace Schoenflies

open Plane

variable {a b p : Plane} {E : Set Piece}

/-- Every point of `[a, b]` at a prescribed distance from `a` — the surjectivity of the
coordinate, which is what lets an argument name a point "just ahead" of another. -/
theorem exists_mem_segment_dist (hab : a ≠ b) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ dist a b) :
    ∃ x ∈ segment ℝ a b, dist a x = t := by
  have hd : 0 < dist a b := dist_pos.2 hab
  refine ⟨AffineMap.lineMap a b (t / dist a b), ?_, ?_⟩
  · rw [segment_eq_image_lineMap]
    exact ⟨t / dist a b, ⟨by positivity, by rw [div_le_one hd]; exact ht1⟩, rfl⟩
  · rw [dist_left_lineMap_of_nonneg a b (by positivity)]
    field_simp

/-- The coordinate of a point of `[a, b]` lies between `0` and the segment's length. -/
theorem dist_le_dist_of_mem_segment {x : Plane} (hab : a ≠ b) (hx : x ∈ segment ℝ a b) :
    dist a x ≤ dist a b :=
  (dist_le_of_mem_segment hab (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
    (by rw [dist_self]; exact dist_nonneg) hx).2

/-- **The two ends of a piece, near end first.**  Every one-dimensional citation wants them in
that order, and which of the two names is the near one is none of the caller's business. -/
theorem exists_ordered_ends (a : Plane) (Q : Piece) :
    ∃ u v : Plane, ((u = Q.1 ∧ v = Q.2) ∨ (u = Q.2 ∧ v = Q.1)) ∧ dist a u ≤ dist a v ∧
      segment ℝ u v = Q.seg ∧ openSegment ℝ u v = Q.interior := by
  rcases le_total (dist a Q.1) (dist a Q.2) with h | h
  · exact ⟨Q.1, Q.2, Or.inl ⟨rfl, rfl⟩, h, rfl, rfl⟩
  · exact ⟨Q.2, Q.1, Or.inr ⟨rfl, rfl⟩, h, segment_symm ℝ _ _, openSegment_symm ℝ _ _⟩

/-- Ordered ends of a nondegenerate piece are distinct. -/
theorem ne_of_ordered_ends {Q : Piece} {u v : Plane} (hQ : Q.Nondeg)
    (h : (u = Q.1 ∧ v = Q.2) ∨ (u = Q.2 ∧ v = Q.1)) : u ≠ v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hQ, fun e => hQ e.symm]

/-- **The data of the induction**: a finite family of pieces filling the part of `[a, b]` from
`p` onwards.

`cover` asks nothing at `b` itself, and cannot: at `p = b` the family is empty, and an empty
family covers nothing. -/
structure IsPieceChain (a b p : Plane) (E : Set Piece) : Prop where
  /-- Finitely many pieces. -/
  finite : E.Finite
  /-- None of them a point. -/
  nondeg : ∀ Q ∈ E, Q.Nondeg
  /-- All of them ahead of `p`. -/
  sub : ∀ Q ∈ E, Q.seg ⊆ segment ℝ p b
  /-- The current point is on the ambient segment. -/
  memP : p ∈ segment ℝ a b
  /-- Every end of every piece is interior to none of them — the cut-point condition. -/
  ends : ∀ Q ∈ E, ∀ z, (z = Q.1 ∨ z = Q.2) → ∀ Q' ∈ E, z ∉ Q'.interior
  /-- Distinct pieces have disjoint interiors. -/
  disj : ∀ Q ∈ E, ∀ Q' ∈ E, Q ≠ Q' → ∀ x, x ∈ Q.interior → x ∉ Q'.interior
  /-- Every point ahead of `p`, short of `b`, is on a piece. -/
  cover : ∀ x ∈ segment ℝ p b, x ≠ b → ∃ Q ∈ E, x ∈ Q.seg

namespace IsPieceChain

variable (hC : IsPieceChain a b p E)
include hC

theorem segment_subset : segment ℝ p b ⊆ segment ℝ a b :=
  (convex_segment a b).segment_subset hC.memP (right_mem_segment ℝ a b)

theorem sub_ab : ∀ Q ∈ E, Q.seg ⊆ segment ℝ a b :=
  fun Q hQ => (hC.sub Q hQ).trans hC.segment_subset

/-- The current point is not interior to any piece: every piece lies ahead of it, so its near
end is already at or beyond `p`. -/
theorem notMem_interior (hab : a ≠ b) : ∀ Q ∈ E, p ∉ Q.interior := by
  intro Q hQ hmem
  obtain ⟨u, v, hends, huv, -, hint⟩ := exists_ordered_ends a Q
  have hu : u ∈ segment ℝ a b := by
    refine hC.sub_ab Q hQ ?_
    rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  have hv : v ∈ segment ℝ a b := by
    refine hC.sub_ab Q hQ ?_
    rcases hends with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [right_mem_segment ℝ _ _, left_mem_segment ℝ _ _]
  -- the near end is ahead of `p`, so `p` cannot be strictly beyond it
  have hup : dist a p ≤ dist a u := by
    refine (dist_le_of_mem_segment hab hC.memP (right_mem_segment ℝ a b)
      (dist_le_dist_of_mem_segment hab hC.memP) ?_).1
    refine hC.sub Q hQ ?_
    rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  have := dist_lt_of_mem_openSegment hab hu hv (ne_of_ordered_ends (hC.nondeg Q hQ) hends) huv
    (hint ▸ hmem)
  linarith [this.1]

end IsPieceChain

/-- **The piece leaving the current point.**

Let `m` be the least coordinate of an end of a piece strictly ahead of `p` (the far end `b`
being counted, so that there is one).  A point `x` strictly between `p` and `m` is covered by
some piece; that piece's near end is at or before `p`, because it is at most `x`'s coordinate,
which is short of `m`; and it is at or after `p`, because `p` is interior to no piece and the
far end is beyond `p`.  So the near end **is** `p`.

Stated with explicit hypotheses rather than with `Schoenflies.IsPieceChain`, because it is
applied once at the current point and once at the point one step ahead, and at the latter
the family is no longer confined to what lies beyond. -/
theorem exists_next_piece (hab : a ≠ b) (hfin : E.Finite)
    (hsub : ∀ Q ∈ E, Q.seg ⊆ segment ℝ a b) (hp : p ∈ segment ℝ a b)
    (hpnot : ∀ Q ∈ E, p ∉ Q.interior)
    (hcover : ∀ x ∈ segment ℝ p b, x ≠ b → ∃ Q ∈ E, x ∈ Q.seg) (hpb : p ≠ b) :
    ∃ Q ∈ E, ∃ w, ((p = Q.1 ∧ w = Q.2) ∨ (p = Q.2 ∧ w = Q.1)) ∧ dist a p < dist a w := by
  have hbseg : b ∈ segment ℝ a b := right_mem_segment ℝ a b
  have hpb' : dist a p < dist a b :=
    lt_of_le_of_ne (dist_le_dist_of_mem_segment hab hp)
      fun h => hpb (eq_of_dist_left_eq hab hp hbseg h)
  -- the ends of the pieces, as a finite set of coordinates, together with the far end `b`
  have hendsfin : {z : Plane | ∃ Q ∈ E, z = Q.1 ∨ z = Q.2}.Finite := by
    refine Set.Finite.subset ((hfin.image (fun Q : Piece => Q.1)).union
      (hfin.image (fun Q : Piece => Q.2))) ?_
    rintro z ⟨Q, hQ, rfl | rfl⟩
    exacts [Or.inl ⟨Q, hQ, rfl⟩, Or.inr ⟨Q, hQ, rfl⟩]
  set D : Set ℝ := (fun z => dist a z) '' {z : Plane | ∃ Q ∈ E, z = Q.1 ∨ z = Q.2} ∪
    {dist a b} with hD
  have hDfin : D.Finite := (hendsfin.image _).union (Set.finite_singleton _)
  set D' : Set ℝ := {t ∈ D | dist a p < t} with hD'
  obtain ⟨m, hmD', hmmin⟩ := Set.exists_min_image D' id (hDfin.subset fun _ ht => ht.1)
    ⟨dist a b, Or.inr rfl, hpb'⟩
  have hmlt : dist a p < m := hmD'.2
  have hmle : m ≤ dist a b := hmmin _ ⟨Or.inr rfl, hpb'⟩
  -- a point strictly between `p` and the first end ahead of it
  obtain ⟨x, hxseg, hxd⟩ := exists_mem_segment_dist hab
    (t := (dist a p + m) / 2) (by linarith [dist_nonneg (x := a) (y := p)]) (by linarith)
  have hxlt : dist a x < m := by rw [hxd]; linarith
  have hxgt : dist a p < dist a x := by rw [hxd]; linarith
  have hxpb : x ∈ segment ℝ p b :=
    mem_segment_of_dist_le hab hp hbseg hxseg hxgt.le (by linarith)
  have hxb : x ≠ b := fun h => by rw [h] at hxlt; linarith
  obtain ⟨Q, hQE, hxQ⟩ := hcover x hxpb hxb
  obtain ⟨u, v, hends, huv, hseg, hint⟩ := exists_ordered_ends a Q
  have humem : u = Q.1 ∨ u = Q.2 := by
    rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [.inl rfl, .inr rfl]
  have hvmem : v = Q.1 ∨ v = Q.2 := by
    rcases hends with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [.inr rfl, .inl rfl]
  have hu : u ∈ segment ℝ a b := by
    refine hsub Q hQE ?_
    rcases humem with rfl | rfl
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  have hv : v ∈ segment ℝ a b := by
    refine hsub Q hQE ?_
    rcases hvmem with rfl | rfl
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  obtain ⟨hux, hxv⟩ := dist_le_of_mem_segment hab hu hv huv (hseg ▸ hxQ)
  -- the near end is at or before `p`: it is short of `m`, and `m` is the least end ahead
  have hulep : dist a u ≤ dist a p := by
    by_contra hcon
    have : dist a u ∈ D' := ⟨Or.inl ⟨u, ⟨Q, hQE, humem⟩, rfl⟩, lt_of_not_ge hcon⟩
    have := hmmin _ this
    simp only [id] at this
    linarith
  -- and at or after it: otherwise `p` would be interior to the piece
  have hpleu : dist a p ≤ dist a u := by
    by_contra hcon
    exact hpnot Q hQE (hint ▸ mem_openSegment_of_dist_lt hab hu hv hp (lt_of_not_ge hcon)
      (by linarith))
  have hpu : u = p := eq_of_dist_left_eq hab hu hp (le_antisymm hulep hpleu)
  subst hpu
  refine ⟨Q, hQE, v, ?_, by linarith⟩
  rcases hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  exacts [Or.inl ⟨h₁, h₂⟩, Or.inr ⟨h₁, h₂⟩]

/-- An end of a piece lies on it. -/
theorem mem_seg_of_end {Q : Piece} {z : Plane} (h : z = Q.1 ∨ z = Q.2) : z ∈ Q.seg := by
  rcases h with rfl | rfl
  exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]

/-- **A tiling of a segment is a chain.**  The pieces are walked through from `p` to `b`, one
at a time, in increasing distance from `a`; the walk's edge list is exactly the family.

The induction is on the number of pieces, and the step removes the piece leaving `p`.  Three
of the seven clauses of `Schoenflies.IsPieceChain` are inherited verbatim by the smaller
family; the work is in re-establishing the other two — that everything left lies beyond the
new point, and that it still covers. -/
theorem exists_incWalk_of_chain {G : Graph Plane Piece} (hab : a ≠ b) (hbG : b ∈ V(G)) :
    ∀ (n : ℕ) (p : Plane) (E : Set Piece), E.ncard = n → IsPieceChain a b p E →
      (∀ Q ∈ E, G.IsLink Q Q.1 Q.2) →
      ∃ W : List Piece, (∀ Q, Q ∈ W ↔ Q ∈ E) ∧ G.IsIncWalk (fun z => dist a z) p W b := by
  have hbseg : b ∈ segment ℝ a b := right_mem_segment ℝ a b
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p E hcard hC hlink
  by_cases hpb : p = b
  · -- Nothing is left: a piece would have to lie in the single point `b`.
    subst hpb
    have hE : E = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro Q hQ
      have h1 := hC.sub Q hQ
      rw [segment_same] at h1
      exact hC.nondeg Q hQ
        ((h1 (left_mem_segment ℝ Q.1 Q.2)).trans (h1 (right_mem_segment ℝ Q.1 Q.2)).symm)
    exact ⟨[], by simp [hE], .nil hbG⟩
  · obtain ⟨Q, hQE, w, hQw, hlt⟩ := exists_next_piece hab hC.finite hC.sub_ab hC.memP
      (hC.notMem_interior hab) hC.cover hpb
    have hwQ : w = Q.1 ∨ w = Q.2 := by
      rcases hQw with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [.inr rfl, .inl rfl]
    have hpQ : p = Q.1 ∨ p = Q.2 := by
      rcases hQw with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [.inl rfl, .inr rfl]
    have hQseg : Q.seg = segment ℝ p w := by
      rcases hQw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, segment_symm ℝ _ _]
    have hQint : Q.interior = openSegment ℝ p w := by
      rcases hQw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, openSegment_symm ℝ _ _]
    have hlinkQ : G.IsLink Q p w := by
      have := hlink Q hQE
      rcases hQw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [this, this.symm]
    have hwpb : w ∈ segment ℝ p b := hC.sub Q hQE (mem_seg_of_end hwQ)
    have hwab : w ∈ segment ℝ a b := hC.segment_subset hwpb
    have hwsub : segment ℝ w b ⊆ segment ℝ p b :=
      (convex_segment p b).segment_subset hwpb (right_mem_segment ℝ p b)
    -- The pieces other than `Q`, with the current point moved to `w`.
    have hcov' : ∀ x ∈ segment ℝ w b, x ≠ b → ∃ R ∈ E \ {Q}, x ∈ R.seg := by
      intro x hx hxb
      obtain ⟨R, hRE, hxR⟩ := hC.cover x (hwsub hx) hxb
      by_cases hRQ : R = Q
      · -- `x` is on `Q` and beyond `w`, so it *is* `w`; the piece leaving `w` is a second one
        subst hRQ
        have hxw : x = w := by
          have h1 : dist a x ≤ dist a w :=
            (dist_le_of_mem_segment hab hC.memP hwab hlt.le (hQseg ▸ hxR)).2
          have h2 : dist a w ≤ dist a x :=
            (dist_le_of_mem_segment hab hwab hbseg
              (dist_le_dist_of_mem_segment hab hwab) hx).1
          exact eq_of_dist_left_eq hab (hC.segment_subset (hwsub hx)) hwab (le_antisymm h1 h2)
        subst hxw
        obtain ⟨R', hR'E, w', hR'w, hlt'⟩ := exists_next_piece hab hC.finite hC.sub_ab hwab
          (fun S hS => hC.ends R hRE x hwQ S hS)
          (fun y hy hyb => hC.cover y (hwsub hy) hyb) hxb
        refine ⟨R', ⟨hR'E, ?_⟩, mem_seg_of_end (by
          rcases hR'w with ⟨h, -⟩ | ⟨h, -⟩
          exacts [.inl h, .inr h])⟩
        -- the new piece is not `R`: otherwise it would run backwards
        intro hmem
        rw [Set.mem_singleton_iff] at hmem
        subst hmem
        have : x = p ∨ w' = p := by
          rcases hR'w with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rcases hQw with ⟨f₁, f₂⟩ | ⟨f₁, f₂⟩
          exacts [Or.inl (e₁.trans f₁.symm), Or.inr (e₂.trans f₁.symm),
            Or.inr (e₂.trans f₁.symm), Or.inl (e₁.trans f₁.symm)]
        rcases this with h | h
        · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
        · rw [h] at hlt'; linarith
      · exact ⟨R, ⟨hRE, by simpa using hRQ⟩, hxR⟩
    have hsub' : ∀ R ∈ E \ {Q}, R.seg ⊆ segment ℝ w b := by
      rintro R ⟨hRE, hRQ⟩ y hy
      rw [Set.mem_singleton_iff] at hRQ
      obtain ⟨u, v, hends, huv, hseg, hint⟩ := exists_ordered_ends a R
      have hu : u ∈ segment ℝ a b :=
        hC.sub_ab R hRE (mem_seg_of_end (by
          rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩
          exacts [.inl rfl, .inr rfl]))
      have hv : v ∈ segment ℝ a b :=
        hC.sub_ab R hRE (mem_seg_of_end (by
          rcases hends with ⟨-, rfl⟩ | ⟨-, rfl⟩
          exacts [.inr rfl, .inl rfl]))
      have hpu : dist a p ≤ dist a u :=
        (dist_le_of_mem_segment hab hC.memP hbseg (dist_le_dist_of_mem_segment hab hC.memP)
          (hC.sub R hRE (mem_seg_of_end (by
            rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩
            exacts [.inl rfl, .inr rfl])))).1
      have huv' : dist a u < dist a v :=
        lt_of_le_of_ne huv fun h =>
          ne_of_ordered_ends (hC.nondeg R hRE) hends (eq_of_dist_left_eq hab hu hv h)
      have hwnot : w ∉ openSegment ℝ u v := hint ▸ hC.ends Q hQE w hwQ R hRE
      have hdi : dist a w ≤ dist a u ∨ dist a v ≤ dist a w := by
        by_contra hcon
        push Not at hcon
        exact hwnot (mem_openSegment_of_dist_lt hab hu hv hwab hcon.1 hcon.2)
      rcases hdi with hdi | hdi
      · obtain ⟨h1, h2⟩ := dist_le_of_mem_segment hab hu hv huv (hseg ▸ hy)
        exact mem_segment_of_dist_le hab hwab hbseg (hC.sub_ab R hRE hy) (hdi.trans h1)
          (h2.trans (dist_le_dist_of_mem_segment hab hv))
      · -- `R` would sit inside `Q`, and their interiors would then meet
        exfalso
        obtain ⟨y', hy'seg, hy'd⟩ := exists_mem_segment_dist hab
          (t := (dist a u + dist a v) / 2) (by linarith [dist_nonneg (x := a) (y := u)])
          (by linarith [dist_le_dist_of_mem_segment hab hv])
        refine hC.disj R hRE Q hQE hRQ y' ?_ ?_
        · exact hint ▸ mem_openSegment_of_dist_lt hab hu hv hy'seg
            (by rw [hy'd]; linarith) (by rw [hy'd]; linarith)
        · exact hQint ▸ mem_openSegment_of_dist_lt hab hC.memP hwab hy'seg
            (by rw [hy'd]; linarith) (by rw [hy'd]; linarith)
    have hC' : IsPieceChain a b w (E \ {Q}) :=
      { finite := hC.finite.subset Set.sdiff_subset
        nondeg := fun R hR => hC.nondeg R hR.1
        sub := hsub'
        memP := hwab
        ends := fun R hR z hz R' hR' => hC.ends R hR.1 z hz R' hR'.1
        disj := fun R hR R' hR' hne => hC.disj R hR.1 R' hR'.1 hne
        cover := hcov' }
    have hcard' : (E \ {Q}).ncard < n := by
      rw [← hcard]; exact Set.ncard_sdiff_singleton_lt_of_mem hQE hC.finite
    obtain ⟨W, hWmem, hWwalk⟩ :=
      ih _ hcard' w (E \ {Q}) rfl hC' (fun R hR => hlink R hR.1)
    refine ⟨Q :: W, fun R => ?_, .cons hlinkQ hlt hWwalk⟩
    simp only [List.mem_cons, hWmem, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨h, -⟩)
      exacts [hQE, h]
    · intro hR
      by_cases h : R = Q
      · exact Or.inl h
      · exact Or.inr ⟨hR, h⟩

/-! ## Part 3: the perimeter coordinate of a square boundary

The four sides of the square are axis-parallel, so on each of them the Euclidean distance from
the side's first corner is the difference of one coordinate.  `Schoenflies.sqCoord` glues the
four into one function on the plane: the distance travelled from the north-east corner going
counterclockwise.  It is `dist` from the side's first corner plus a multiple of `2r`, and that
is the *only* property of it that is ever used. -/

variable {c z : Plane} {r : ℝ}

open Plane

/-- The distance between two points at the same height. -/
theorem dist_eq_abs_fst {z w : Plane} (h : z 1 = w 1) : dist z w = |z 0 - w 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, h, sub_self,
    abs_zero]
  rw [show |z 0 - w 0| ^ 2 + (0 : ℝ) ^ 2 = |z 0 - w 0| ^ 2 by ring, Real.sqrt_sq_eq_abs,
    abs_abs]

/-- The distance between two points on the same vertical. -/
theorem dist_eq_abs_snd {z w : Plane} (h : z 0 = w 0) : dist z w = |z 1 - w 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, h, sub_self,
    abs_zero]
  rw [show (0 : ℝ) ^ 2 + |z 1 - w 1| ^ 2 = |z 1 - w 1| ^ 2 by ring, Real.sqrt_sq_eq_abs,
    abs_abs]

theorem dist_sqNE_sqNW (c : Plane) (hr : 0 ≤ r) : dist (sqNE c r) (sqNW c r) = 2 * r := by
  rw [dist_eq_abs_fst (by simp)]
  simp only [sqNE_zero, sqNW_zero]
  rw [show c 0 + r - (c 0 - r) = 2 * r by ring, abs_of_nonneg (by linarith)]

theorem dist_sqNW_sqSW (c : Plane) (hr : 0 ≤ r) : dist (sqNW c r) (sqSW c r) = 2 * r := by
  rw [dist_eq_abs_snd (by simp)]
  simp only [sqNW_one, sqSW_one]
  rw [show c 1 + r - (c 1 - r) = 2 * r by ring, abs_of_nonneg (by linarith)]

theorem dist_sqSW_sqSE (c : Plane) (hr : 0 ≤ r) : dist (sqSW c r) (sqSE c r) = 2 * r := by
  rw [dist_eq_abs_fst (by simp)]
  simp only [sqSW_zero, sqSE_zero]
  rw [show c 0 - r - (c 0 + r) = -(2 * r) by ring, abs_neg, abs_of_nonneg (by linarith)]

theorem dist_sqSE_sqNE (c : Plane) (hr : 0 ≤ r) : dist (sqSE c r) (sqNE c r) = 2 * r := by
  rw [dist_eq_abs_snd (by simp)]
  simp only [sqSE_one, sqNE_one]
  rw [show c 1 - r - (c 1 + r) = -(2 * r) by ring, abs_neg, abs_of_nonneg (by linarith)]

/-! ### The distance from a side's first corner, in coordinates -/

theorem dist_sqNE_of_mem_top (hr : 0 ≤ r) (hz : z ∈ segment ℝ (sqNE c r) (sqNW c r)) :
    dist (sqNE c r) z = c 0 + r - z 0 := by
  rw [mem_seg_top hr] at hz
  rw [dist_eq_abs_fst (by simp [hz.1]), sqNE_zero,
    abs_of_nonneg (by have := (abs_le.1 hz.2).2; linarith)]

theorem dist_sqNW_of_mem_left (hr : 0 ≤ r) (hz : z ∈ segment ℝ (sqNW c r) (sqSW c r)) :
    dist (sqNW c r) z = c 1 + r - z 1 := by
  rw [mem_seg_left hr] at hz
  rw [dist_eq_abs_snd (by simp [hz.1]), sqNW_one,
    abs_of_nonneg (by have := (abs_le.1 hz.2).2; linarith)]

theorem dist_sqSW_of_mem_bottom (hr : 0 ≤ r) (hz : z ∈ segment ℝ (sqSW c r) (sqSE c r)) :
    dist (sqSW c r) z = z 0 - (c 0 - r) := by
  rw [mem_seg_bottom hr] at hz
  rw [dist_eq_abs_fst (by simp [hz.1]), sqSW_zero, abs_sub_comm,
    abs_of_nonneg (by have := (abs_le.1 hz.2).1; linarith)]

theorem dist_sqSE_of_mem_right (hr : 0 ≤ r) (hz : z ∈ segment ℝ (sqSE c r) (sqNE c r)) :
    dist (sqSE c r) z = z 1 - (c 1 - r) := by
  rw [mem_seg_right hr] at hz
  rw [dist_eq_abs_snd (by simp [hz.1]), sqSE_one, abs_sub_comm,
    abs_of_nonneg (by have := (abs_le.1 hz.2).1; linarith)]

/-! ### Where two sides meet -/

theorem eq_sqNW_of_mem_top_left (hr : 0 ≤ r) (h₁ : z ∈ segment ℝ (sqNE c r) (sqNW c r))
    (h₂ : z ∈ segment ℝ (sqNW c r) (sqSW c r)) : z = sqNW c r := by
  rw [mem_seg_top hr] at h₁
  rw [mem_seg_left hr] at h₂
  ext i
  fin_cases i
  exacts [h₂.1, h₁.1]

theorem notMem_top_of_mem_bottom (hr : 0 < r) (h₁ : z ∈ segment ℝ (sqSW c r) (sqSE c r)) :
    z ∉ segment ℝ (sqNE c r) (sqNW c r) := by
  rw [mem_seg_bottom hr.le] at h₁
  rw [mem_seg_top hr.le]
  rintro ⟨h, -⟩
  rw [h₁.1] at h
  linarith

theorem eq_sqNE_of_mem_top_right (hr : 0 ≤ r) (h₁ : z ∈ segment ℝ (sqNE c r) (sqNW c r))
    (h₂ : z ∈ segment ℝ (sqSE c r) (sqNE c r)) : z = sqNE c r := by
  rw [mem_seg_top hr] at h₁
  rw [mem_seg_right hr] at h₂
  ext i
  fin_cases i
  exacts [h₂.1, h₁.1]

theorem eq_sqSW_of_mem_left_bottom (hr : 0 ≤ r) (h₁ : z ∈ segment ℝ (sqNW c r) (sqSW c r))
    (h₂ : z ∈ segment ℝ (sqSW c r) (sqSE c r)) : z = sqSW c r := by
  rw [mem_seg_left hr] at h₁
  rw [mem_seg_bottom hr] at h₂
  ext i
  fin_cases i
  exacts [h₁.1, h₂.1]

theorem notMem_left_of_mem_right (hr : 0 < r) (h₁ : z ∈ segment ℝ (sqSE c r) (sqNE c r)) :
    z ∉ segment ℝ (sqNW c r) (sqSW c r) := by
  rw [mem_seg_right hr.le] at h₁
  rw [mem_seg_left hr.le]
  rintro ⟨h, -⟩
  rw [h₁.1] at h
  linarith

theorem eq_sqSE_of_mem_bottom_right (hr : 0 ≤ r) (h₁ : z ∈ segment ℝ (sqSW c r) (sqSE c r))
    (h₂ : z ∈ segment ℝ (sqSE c r) (sqNE c r)) : z = sqSE c r := by
  rw [mem_seg_bottom hr] at h₁
  rw [mem_seg_right hr] at h₂
  ext i
  fin_cases i
  exacts [h₂.1, h₁.1]

/-! ### The perimeter coordinate -/

open scoped Classical in
/-- **The perimeter coordinate**: the distance travelled from the north-east corner going
counterclockwise round the boundary of the square.  Junk away from the boundary.

The four branches agree at the three corners where consecutive sides meet, so the value is the
geometric one on all four sides at once — with the single exception of the north-east corner
itself, where the walk both starts and would end.  That exception is the whole reason the
closing edge of the cycle has to be split off. -/
noncomputable def sqCoord (c : Plane) (r : ℝ) (z : Plane) : ℝ :=
  if z ∈ segment ℝ (sqNE c r) (sqNW c r) then dist (sqNE c r) z
  else if z ∈ segment ℝ (sqNW c r) (sqSW c r) then 2 * r + dist (sqNW c r) z
  else if z ∈ segment ℝ (sqSW c r) (sqSE c r) then 4 * r + dist (sqSW c r) z
  else 6 * r + dist (sqSE c r) z

theorem sqCoord_top (hz : z ∈ segment ℝ (sqNE c r) (sqNW c r)) :
    sqCoord c r z = dist (sqNE c r) z := by
  classical
  rw [sqCoord, ite_eq_left hz]

theorem sqCoord_left (hr : 0 ≤ r) (hz : z ∈ segment ℝ (sqNW c r) (sqSW c r)) :
    sqCoord c r z = 2 * r + dist (sqNW c r) z := by
  classical
  by_cases htop : z ∈ segment ℝ (sqNE c r) (sqNW c r)
  · -- the shared corner, where the two formulas agree
    obtain rfl := eq_sqNW_of_mem_top_left hr htop hz
    rw [sqCoord, ite_eq_left htop, dist_sqNE_sqNW c hr, dist_self, add_zero]
  · rw [sqCoord, ite_eq_right htop, ite_eq_left hz]

theorem sqCoord_bottom (hr : 0 < r) (hz : z ∈ segment ℝ (sqSW c r) (sqSE c r)) :
    sqCoord c r z = 4 * r + dist (sqSW c r) z := by
  classical
  have htop : z ∉ segment ℝ (sqNE c r) (sqNW c r) := notMem_top_of_mem_bottom hr hz
  by_cases hleft : z ∈ segment ℝ (sqNW c r) (sqSW c r)
  · obtain rfl := eq_sqSW_of_mem_left_bottom hr.le hleft hz
    rw [sqCoord, ite_eq_right htop, ite_eq_left hleft, dist_sqNW_sqSW c hr.le, dist_self, add_zero]
    ring
  · rw [sqCoord, ite_eq_right htop, ite_eq_right hleft, ite_eq_left hz]

theorem sqCoord_right (hr : 0 < r) (hz : z ∈ segment ℝ (sqSE c r) (sqNE c r))
    (hne : z ≠ sqNE c r) : sqCoord c r z = 6 * r + dist (sqSE c r) z := by
  classical
  have htop : z ∉ segment ℝ (sqNE c r) (sqNW c r) :=
    fun h => hne (eq_sqNE_of_mem_top_right hr.le h hz)
  have hleft : z ∉ segment ℝ (sqNW c r) (sqSW c r) := notMem_left_of_mem_right hr hz
  by_cases hbot : z ∈ segment ℝ (sqSW c r) (sqSE c r)
  · obtain rfl := eq_sqSE_of_mem_bottom_right hr.le hbot hz
    rw [sqCoord, ite_eq_right htop, ite_eq_right hleft, ite_eq_left hbot, dist_sqSW_sqSE c hr.le, dist_self,
      add_zero]
    ring
  · rw [sqCoord, ite_eq_right htop, ite_eq_right hleft, ite_eq_right hbot]

/-! ## Part 4: the overlay edges on one side

A nondegenerate straight segment inside the boundary of a square lies inside **one** side: its
midpoint is on the boundary, so one of the two coordinates is extreme there, and an average of
two numbers at most `c i + r` can only equal `c i + r` when both are.  That is
`Schoenflies.exists_side_of_mem_squareEdges`, and it is the only genuinely two-dimensional step
in the file. -/

variable {pieces : List Piece} {points : List Plane}

/-- The edges of the overlay lying on one prescribed side of the square. -/
def sideEdges (pieces : List Piece) (points : List Plane) (c : Plane) (r : ℝ) (S : Piece) :
    Set Piece := {Q | Q ∈ squareEdges pieces points c r ∧ Q.seg ⊆ S.seg}

/-- A coordinate of a point of a segment lies on the segment of the coordinates: the coordinate
map is linear. -/
theorem coord_mem_segment {y u v : Plane} (i : Fin 2) (h : y ∈ segment ℝ u v) :
    y i ∈ segment ℝ (u i) (v i) := by
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := h
  exact ⟨p, q, hp, hq, hpq, by rw [Plane.smul_add_apply]; simp [smul_eq_mul]⟩

/-- A point of the boundary of a square has both coordinates within `r` of the centre's. -/
theorem abs_le_of_mem_frontier {y : Plane} (hy : y ∈ frontier (closedSquare c r)) :
    |y 0 - c 0| ≤ r ∧ |y 1 - c 1| ≤ r := by
  rw [mem_frontier_closedSquare] at hy
  exact ⟨hy ▸ le_max_left _ _, hy ▸ le_max_right _ _⟩

/-- **Every edge of the overlay on a square lies on one of the four sides.** -/
theorem exists_side_of_mem_squareEdges (hr : 0 < r)
    {Q : Piece} (hQ : Q ∈ squareEdges pieces points c r) :
    ∃ S ∈ squarePieces c r, Q ∈ sideEdges pieces points c r S := by
  obtain ⟨hQov, hQfr⟩ := hQ
  -- both ends, and the midpoint, are on the boundary
  have h1 := abs_le_of_mem_frontier (hQfr (left_mem_segment ℝ Q.1 Q.2))
  have h2 := abs_le_of_mem_frontier (hQfr (right_mem_segment ℝ Q.1 Q.2))
  have hmseg : (2⁻¹ : ℝ) • Q.1 + (2⁻¹ : ℝ) • Q.2 ∈ Q.seg :=
    ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
  have hm0 : ((2⁻¹ : ℝ) • Q.1 + (2⁻¹ : ℝ) • Q.2) 0 = (Q.1 0 + Q.2 0) / 2 := by
    rw [Plane.smul_add_apply]; ring
  have hm1 : ((2⁻¹ : ℝ) • Q.1 + (2⁻¹ : ℝ) • Q.2) 1 = (Q.1 1 + Q.2 1) / 2 := by
    rw [Plane.smul_add_apply]; ring
  have hmax : max |(Q.1 0 + Q.2 0) / 2 - c 0| |(Q.1 1 + Q.2 1) / 2 - c 1| = r := by
    have := mem_frontier_closedSquare.1 (hQfr hmseg)
    rwa [hm0, hm1] at this
  -- a coordinate that both ends share is shared by every point of the piece
  have key : ∀ (i : Fin 2) (t : ℝ), Q.1 i = t → Q.2 i = t → ∀ y ∈ Q.seg, y i = t := by
    intro i t hu' hv' y hy
    have hc := coord_mem_segment i (show y ∈ segment ℝ Q.1 Q.2 from hy)
    rw [hu', hv', segment_same, mem_singleton_iff] at hc
    exact hc
  simp only [abs_le] at h1 h2
  rcases max_choice |(Q.1 0 + Q.2 0) / 2 - c 0| |(Q.1 1 + Q.2 1) / 2 - c 1| with hch | hch <;>
      rw [hch] at hmax <;> rcases (abs_eq hr.le).1 hmax with heq | heq
  · -- the east side
    have e₁ : Q.1 0 = c 0 + r := by linarith [h1.1.2, h2.1.2]
    have e₂ : Q.2 0 = c 0 + r := by linarith [h1.1.2, h2.1.2]
    exact ⟨(sqSE c r, sqNE c r), by simp [squarePieces], ⟨hQov, hQfr⟩, fun y hy =>
      (mem_seg_right hr.le).2 ⟨key 0 (c 0 + r) e₁ e₂ y hy,
        (abs_le_of_mem_frontier (hQfr hy)).2⟩⟩
  · -- the west side
    have e₁ : Q.1 0 = c 0 - r := by linarith [h1.1.1, h2.1.1]
    have e₂ : Q.2 0 = c 0 - r := by linarith [h1.1.1, h2.1.1]
    exact ⟨(sqNW c r, sqSW c r), by simp [squarePieces], ⟨hQov, hQfr⟩, fun y hy =>
      (mem_seg_left hr.le).2 ⟨key 0 (c 0 - r) e₁ e₂ y hy,
        (abs_le_of_mem_frontier (hQfr hy)).2⟩⟩
  · -- the north side
    have e₁ : Q.1 1 = c 1 + r := by linarith [h1.2.2, h2.2.2]
    have e₂ : Q.2 1 = c 1 + r := by linarith [h1.2.2, h2.2.2]
    exact ⟨(sqNE c r, sqNW c r), by simp [squarePieces], ⟨hQov, hQfr⟩, fun y hy =>
      (mem_seg_top hr.le).2 ⟨key 1 (c 1 + r) e₁ e₂ y hy,
        (abs_le_of_mem_frontier (hQfr hy)).1⟩⟩
  · -- the south side
    have e₁ : Q.1 1 = c 1 - r := by linarith [h1.2.1, h2.2.1]
    have e₂ : Q.2 1 = c 1 - r := by linarith [h1.2.1, h2.2.1]
    exact ⟨(sqSW c r, sqSE c r), by simp [squarePieces], ⟨hQov, hQfr⟩, fun y hy =>
      (mem_seg_bottom hr.le).2 ⟨key 1 (c 1 - r) e₁ e₂ y hy,
        (abs_le_of_mem_frontier (hQfr hy)).1⟩⟩

/-! ## Part 5: the four sides, chained

Each side of the square is a source segment of the overlay, so the edges lying on it tile it,
and Part 2 walks through them.  The four walks are then glued at the corners. -/

theorem mem_vertexSet_squareGraph_iff {y : Plane} :
    y ∈ V(squareGraph pieces points c r) ↔
      ∃ Q ∈ squareEdges pieces points c r, y = Q.1 ∨ y = Q.2 := Iff.rfl

theorem mem_edgeSet_squareGraph_iff {Q : Piece} :
    Q ∈ E(squareGraph pieces points c r) ↔ Q ∈ squareEdges pieces points c r := Iff.rfl

/-- An end of an edge is incident with it. -/
theorem inc_of_mem_squareEdges {Q : Piece} {y : Plane}
    (hQ : Q ∈ squareEdges pieces points c r) (hy : y = Q.1 ∨ y = Q.2) :
    (squareGraph pieces points c r).Inc Q y := by
  rcases hy with rfl | rfl
  exacts [⟨Q.2, hQ, Or.inl ⟨rfl, rfl⟩⟩, ⟨Q.1, hQ, Or.inr ⟨rfl, rfl⟩⟩]

/-- Every edge of the graph is drawn where its own name says. -/
theorem isLink_of_mem_squareEdges {Q : Piece} (hQ : Q ∈ squareEdges pieces points c r) :
    (squareGraph pieces points c r).IsLink Q Q.1 Q.2 := ⟨hQ, Or.inl ⟨rfl, rfl⟩⟩

/-- A side of the square lies on its boundary. -/
theorem side_subset_frontier (hr : 0 ≤ r) {S : Piece} (hS : S ∈ squarePieces c r) :
    S.seg ⊆ frontier (closedSquare c r) := by
  rw [← cover_squarePieces c hr]
  exact fun y hy => Set.mem_iUnion₂.2 ⟨S, hS, hy⟩

/-! ### The subdivision of one source segment

Nothing about squares enters here.  `Schoenflies/SquareMeshConnected.lean` records this as the
theorem missing from `main` — "the subdivision of a segment at a finite point set is a path" —
that blocks `prop:anchored-square-mesh` from being carried over to `Schoenflies.squareMesh`. -/

/-- The edges of an overlay lying inside one of its source segments. -/
def insideEdges (pieces : List Piece) (points : List Plane) (P₀ : Piece) : Set Piece :=
  {Q | Q ∈ overlayPieces pieces points ∧ Q.seg ⊆ P₀.seg}

/-- **The edges inside one source segment tile it.**  Every clause is a property of the
polygonal overlay already on `main`; the covering clause is the one that needs `P₀` to be a
source segment. -/
theorem isPieceChain_insideEdges (hnd : ∀ P ∈ pieces, P.Nondeg)
    (hEnds : EndsAreCut pieces points) (hMeets : MeetsAreCut pieces points) {P₀ : Piece}
    (hP₀ : P₀ ∈ pieces) : IsPieceChain P₀.1 P₀.2 P₀.1 (insideEdges pieces points P₀) where
  finite := (overlayPieces pieces points).finite_toSet.subset fun _ h => h.1
  nondeg := fun Q hQ => overlayPieces_nondeg points hnd Q hQ.1
  sub := fun Q hQ => hQ.2
  memP := left_mem_segment ℝ P₀.1 P₀.2
  ends := fun Q hQ z hz Q' hQ' =>
    overlayPieces_avoids hnd z (overlayPieces_ends_cut hEnds Q hQ.1 z hz) Q' hQ'.1
  disj := fun Q hQ Q' hQ' hne x hx =>
    overlayPieces_disjoint_interiors hnd hEnds hMeets hQ.1 hQ'.1 hne hx
  cover := by
    intro x hx _
    obtain ⟨Q, hQ, hxQ, hQsub⟩ := exists_overlayPiece_mem_subset (points := points) hP₀ hx
    exact ⟨Q, ⟨hQ, hQsub⟩, hxQ⟩

/-- **The subdivision of one source segment of an overlay is a path**, from one end of the
segment to the other, taking every overlay edge inside it exactly once, in increasing distance
from the first end. -/
theorem exists_incWalk_insideEdges (hnd : ∀ P ∈ pieces, P.Nondeg)
    (hEnds : EndsAreCut pieces points) (hMeets : MeetsAreCut pieces points) {P₀ : Piece}
    (hP₀ : P₀ ∈ pieces) (hP₀nd : P₀.Nondeg) :
    ∃ W : List Piece, (∀ Q, Q ∈ W ↔ Q ∈ insideEdges pieces points P₀) ∧
      (overlayGraph pieces points).IsIncWalk (fun z => dist P₀.1 z) P₀.1 W P₀.2 := by
  -- the far end of the source segment is a cut point, hence a vertex
  obtain ⟨Q, hQ, hend, -⟩ := exists_overlayPiece_end_subset (points := points) hnd
    (hEnds P₀ hP₀ P₀.2 (Or.inr rfl)) hP₀ (right_mem_segment ℝ P₀.1 P₀.2)
  exact exists_incWalk_of_chain (G := overlayGraph pieces points) hP₀nd ⟨Q, hQ, hend⟩
    _ P₀.1 _ rfl
    (isPieceChain_insideEdges hnd hEnds hMeets hP₀) fun R hR => ⟨hR.1, Or.inl ⟨rfl, rfl⟩⟩

/-- On a side of the square, "inside the boundary" is automatic. -/
theorem sideEdges_eq_insideEdges (hr : 0 ≤ r) {S : Piece} (hS : S ∈ squarePieces c r) :
    sideEdges pieces points c r S = insideEdges pieces points S := by
  ext Q
  exact ⟨fun h => ⟨h.1.1, h.2⟩,
    fun h => ⟨⟨h.1, h.2.trans (side_subset_frontier hr hS)⟩, h.2⟩⟩

/-- **The edges on one side tile it.** -/
theorem isPieceChain_sideEdges (hnd : ∀ P ∈ pieces, P.Nondeg) (hEnds : EndsAreCut pieces points)
    (hMeets : MeetsAreCut pieces points) (hr : 0 < r)
    (hsub : ∀ P ∈ squarePieces c r, P ∈ pieces) {S : Piece} (hS : S ∈ squarePieces c r) :
    IsPieceChain S.1 S.2 S.1 (sideEdges pieces points c r S) :=
  sideEdges_eq_insideEdges (pieces := pieces) (points := points) hr.le hS ▸
    isPieceChain_insideEdges hnd hEnds hMeets (hsub S hS)

/-- The far corner of a side is a vertex: it is an end of a source segment, hence a cut
point, and it lies on the boundary. -/
theorem corner_mem_vertexSet (hnd : ∀ P ∈ pieces, P.Nondeg) (hEnds : EndsAreCut pieces points)
    (hr : 0 < r) (hsub : ∀ P ∈ squarePieces c r, P ∈ pieces) {S : Piece}
    (hS : S ∈ squarePieces c r) : S.2 ∈ V(squareGraph pieces points c r) :=
  mem_vertexSet_squareGraph hnd hr.le hsub (hEnds S (hsub S hS) S.2 (Or.inr rfl))
    (side_subset_frontier hr.le hS (right_mem_segment ℝ S.1 S.2))

/-- **The walk along one side**, from its first corner to its second, taking every edge of the
overlay that lies on it exactly once, in increasing distance from the first corner. -/
theorem exists_side_walk (hnd : ∀ P ∈ pieces, P.Nondeg) (hEnds : EndsAreCut pieces points)
    (hMeets : MeetsAreCut pieces points) (hr : 0 < r)
    (hsub : ∀ P ∈ squarePieces c r, P ∈ pieces) {u v : Plane}
    (hS : (u, v) ∈ squarePieces c r) :
    ∃ W : List Piece, (∀ Q, Q ∈ W ↔ Q ∈ sideEdges pieces points c r (u, v)) ∧
      (squareGraph pieces points c r).IsIncWalk (fun z => dist u z) u W v :=
  exists_incWalk_of_chain (squarePieces_nondeg c hr _ hS)
    (corner_mem_vertexSet hnd hEnds hr hsub hS) _ u _ rfl
    (isPieceChain_sideEdges hnd hEnds hMeets hr hsub hS)
    fun _ hQ => isLink_of_mem_squareEdges hQ.1

/-- What a walk of the square graph visits stays inside anything its edges stay inside. -/
theorem walkVertices_squareGraph_subset {u : Plane} {W : List Piece} {T : Set Plane}
    (hu : u ∈ T) (hW : ∀ Q ∈ W, Q.seg ⊆ T) :
    (squareGraph pieces points c r).walkVertices u W ⊆ T := by
  rintro x hx
  rcases Graph.mem_walkVertices_iff.1 hx with rfl | ⟨Q, hQ, y, hy⟩
  · exact hu
  · refine hW Q hQ (mem_seg_of_end ?_)
    rcases hy.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [Or.inl rfl, Or.inr rfl]

/-- A piece all of whose points are one point is degenerate. -/
theorem not_nondeg_of_seg_subset_singleton {Q : Piece} {t : Plane} (h : ∀ y ∈ Q.seg, y = t) :
    ¬ Q.Nondeg := fun hne =>
  hne ((h Q.1 (left_mem_segment ℝ _ _)).trans (h Q.2 (right_mem_segment ℝ _ _)).symm)

/-! ## Part 6: the cycle, and `SquaresTwoConnected`

The four walks are concatenated into a closed walk at the north-east corner.  The perimeter
coordinate increases along the first three sides and along all of the fourth but its last step,
which returns to the corner where the coordinate is `0`; so that step is split off and becomes
the distinguished edge of `Graph.IsCycleThrough`. -/

theorem sqNW_ne_sqNE (c : Plane) (hr : 0 < r) : sqNW c r ≠ sqNE c r := by
  intro h
  have h0 := congrArg (fun p : Plane => p 0) h
  simp only [sqNW_zero, sqNE_zero] at h0
  linarith

theorem sqSE_ne_sqNE (c : Plane) (hr : 0 < r) : sqSE c r ≠ sqNE c r := by
  intro h
  have h1 := congrArg (fun p : Plane => p 1) h
  simp only [sqSE_one, sqNE_one] at h1
  linarith

/-- **The boundary cycle of a subdivided square.**  The whole of `squareGraph` is a cycle: an
edge `e`, a detour `D` running the other way round, and a third vertex.  The second clause is
what makes the first usable — `Graph.IsLongCycle.isTwoConnected` proves the *cycle graph*
2-connected, and here the cycle graph is the graph itself. -/
theorem exists_isLongCycle_squareGraph (hnd : ∀ P ∈ pieces, P.Nondeg)
    (hEnds : EndsAreCut pieces points) (hMeets : MeetsAreCut pieces points) (hr : 0 < r)
    (hsub : ∀ P ∈ squarePieces c r, P ∈ pieces) :
    ∃ (e : Piece) (u v : Plane) (D : List Piece) (w : Plane),
      (squareGraph pieces points c r).IsLongCycle e u v D w ∧
        (squareGraph pieces points c r).cycleGraph u e D = squareGraph pieces points c r := by
  set K := squareGraph pieces points c r with hKdef
  have hS₁ : (sqNE c r, sqNW c r) ∈ squarePieces c r := by simp [squarePieces]
  have hS₂ : (sqNW c r, sqSW c r) ∈ squarePieces c r := by simp [squarePieces]
  have hS₃ : (sqSW c r, sqSE c r) ∈ squarePieces c r := by simp [squarePieces]
  have hS₄ : (sqSE c r, sqNE c r) ∈ squarePieces c r := by simp [squarePieces]
  obtain ⟨W₁, hm₁, hw₁⟩ := exists_side_walk hnd hEnds hMeets hr hsub hS₁
  obtain ⟨W₂, hm₂, hw₂⟩ := exists_side_walk hnd hEnds hMeets hr hsub hS₂
  obtain ⟨W₃, hm₃, hw₃⟩ := exists_side_walk hnd hEnds hMeets hr hsub hS₃
  obtain ⟨W₄, hm₄, hw₄⟩ := exists_side_walk hnd hEnds hMeets hr hsub hS₄
  -- each walk stays on its own side …
  have hv₁ : K.walkVertices (sqNE c r) W₁ ⊆ segment ℝ (sqNE c r) (sqNW c r) :=
    walkVertices_squareGraph_subset (left_mem_segment ℝ _ _) fun Q hQ => ((hm₁ Q).1 hQ).2
  have hv₂ : K.walkVertices (sqNW c r) W₂ ⊆ segment ℝ (sqNW c r) (sqSW c r) :=
    walkVertices_squareGraph_subset (left_mem_segment ℝ _ _) fun Q hQ => ((hm₂ Q).1 hQ).2
  have hv₃ : K.walkVertices (sqSW c r) W₃ ⊆ segment ℝ (sqSW c r) (sqSE c r) :=
    walkVertices_squareGraph_subset (left_mem_segment ℝ _ _) fun Q hQ => ((hm₃ Q).1 hQ).2
  -- … so the distance from its own corner is the perimeter coordinate, up to the offset
  have hc₁ : K.IsIncWalk (sqCoord c r) (sqNE c r) W₁ (sqNW c r) :=
    hw₁.congr_walkVertices fun x hx => (sqCoord_top (hv₁ hx)).symm
  have hc₂ : K.IsIncWalk (sqCoord c r) (sqNW c r) W₂ (sqSW c r) :=
    (hw₂.const_add (2 * r)).congr_walkVertices fun x hx => (sqCoord_left hr.le (hv₂ hx)).symm
  have hc₃ : K.IsIncWalk (sqCoord c r) (sqSW c r) W₃ (sqSE c r) :=
    (hw₃.const_add (4 * r)).congr_walkVertices fun x hx => (sqCoord_bottom hr (hv₃ hx)).symm
  -- the fourth side, with its last step split off: it returns to coordinate `0`
  obtain ⟨W₄', e, z, hW₄eq, hw₄', hlinke, hlte⟩ :=
    (hw₄.const_add (6 * r)).split_last (sqSE_ne_sqNE c hr)
  have hv₄ : K.walkVertices (sqSE c r) W₄' ⊆ segment ℝ (sqSE c r) (sqNE c r) :=
    walkVertices_squareGraph_subset (left_mem_segment ℝ _ _) fun Q hQ =>
      ((hm₄ Q).1 (by rw [hW₄eq]; exact List.mem_append_left _ hQ)).2
  have hzright : z ∈ segment ℝ (sqSE c r) (sqNE c r) :=
    hv₄ hw₄'.isWalk.target_mem_walkVertices
  have hne₄ : ∀ x ∈ K.walkVertices (sqSE c r) W₄', x ≠ sqNE c r := by
    intro x hx hxeq
    have h1 := hw₄'.le_target x hx
    rw [hxeq] at h1
    exact absurd hlte (not_lt.2 h1)
  have hzne : z ≠ sqNE c r := hne₄ z hw₄'.isWalk.target_mem_walkVertices
  have hc₄ : K.IsIncWalk (sqCoord c r) (sqSE c r) W₄' z :=
    hw₄'.congr_walkVertices fun x hx => (sqCoord_right hr (hv₄ hx) (hne₄ x hx)).symm
  set D : List Piece := W₁ ++ W₂ ++ W₃ ++ W₄' with hDdef
  have hD : K.IsIncWalk (sqCoord c r) (sqNE c r) D z := ((hc₁.append hc₂).append hc₃).append hc₄
  have hin₁ : ∀ Q ∈ W₁, Q ∈ D := fun Q h => by
    rw [hDdef]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
  have hin₂ : ∀ Q ∈ W₂, Q ∈ D := fun Q h => by
    rw [hDdef]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  have hin₃ : ∀ Q ∈ W₃, Q ∈ D := fun Q h => by
    rw [hDdef]; exact List.mem_append_left _ (List.mem_append_right _ h)
  have hin₄ : ∀ Q ∈ W₄', Q ∈ D := fun Q h => by
    rw [hDdef]; exact List.mem_append_right _ h
  -- the closing edge is on the east side, and on no other
  have heE₄ : e ∈ sideEdges pieces points c r (sqSE c r, sqNE c r) :=
    (hm₄ e).1 (by rw [hW₄eq]; simp)
  have hendeg : e.Nondeg := overlayPieces_nondeg points hnd e heE₄.1.1
  have henotD : e ∉ D := by
    rw [hDdef]
    simp only [List.mem_append, not_or]
    refine ⟨⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩
    · exact not_nondeg_of_seg_subset_singleton (t := sqNE c r) (fun y hy =>
        eq_sqNE_of_mem_top_right hr.le (((hm₁ e).1 h).2 hy) (heE₄.2 hy)) hendeg
    · exact notMem_left_of_mem_right hr (heE₄.2 (left_mem_segment ℝ e.1 e.2))
        (((hm₂ e).1 h).2 (left_mem_segment ℝ e.1 e.2))
    · exact not_nondeg_of_seg_subset_singleton (t := sqSE c r) (fun y hy =>
        eq_sqSE_of_mem_bottom_right hr.le (((hm₃ e).1 h).2 hy) (heE₄.2 hy)) hendeg
    · have hnodup : W₄.Nodup := hw₄.isPath.nodup
      rw [hW₄eq] at hnodup
      exact (List.nodup_append.1 hnodup).2.2 e h e (by simp) rfl
  have hcyc : K.IsCycleThrough e (sqNE c r) z D := ⟨hlinke.symm, hD.isPath, henotD⟩
  -- the third vertex: the north-west corner
  have hNWmem : sqNW c r ∈ K.walkVertices (sqNE c r) D :=
    Graph.walkVertices_mono hin₁ hc₁.isWalk.target_mem_walkVertices
  have hNWnez : sqNW c r ≠ z := by
    intro h
    have h1 : sqCoord c r (sqNW c r) = 2 * r := by
      rw [sqCoord_top (right_mem_segment ℝ _ _), dist_sqNE_sqNW c hr.le]
    have h2 : sqCoord c r z = 6 * r + dist (sqSE c r) z := sqCoord_right hr hzright hzne
    rw [h, h2] at h1
    have := dist_nonneg (x := sqSE c r) (y := z)
    linarith
  refine ⟨e, sqNE c r, z, D, sqNW c r, ⟨hcyc, hNWmem, sqNW_ne_sqNE c hr, hNWnez⟩, ?_⟩
  -- every edge of the graph is on the cycle
  have hEsub : ∀ Q ∈ squareEdges pieces points c r, Q ∈ D ++ [e] := by
    intro Q hQ
    obtain ⟨S, hS, hQS⟩ := exists_side_of_mem_squareEdges hr hQ
    simp only [squarePieces, List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact List.mem_append_left _ (hin₁ Q ((hm₁ Q).2 hQS))
    · exact List.mem_append_left _ (hin₂ Q ((hm₂ Q).2 hQS))
    · exact List.mem_append_left _ (hin₃ Q ((hm₃ Q).2 hQS))
    · have hQ₄ : Q ∈ W₄ := (hm₄ Q).2 hQS
      rw [hW₄eq] at hQ₄
      rcases List.mem_append.1 hQ₄ with h | h
      · exact List.mem_append_left _ (hin₄ Q h)
      · exact List.mem_append_right _ h
  -- and every vertex is visited
  have hVsub : V(K) ⊆ K.walkVertices (sqNE c r) D := by
    rintro y ⟨Q, hQ, hy⟩
    rcases List.mem_append.1 (hEsub Q hQ) with h | h
    · exact Graph.mem_walkVertices_of_mem_covered ⟨Q, h, inc_of_mem_squareEdges hQ hy⟩
    · rw [List.mem_singleton] at h
      subst h
      have hyz : y = z ∨ y = sqNE c r := by
        rcases hlinke.2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hy with rfl | rfl
        exacts [Or.inl h₁.symm, Or.inr h₂.symm, Or.inr h₂.symm, Or.inl h₁.symm]
      rcases hyz with rfl | rfl
      exacts [hD.isWalk.target_mem_walkVertices, Graph.mem_walkVertices_self]
  refine le_antisymm hcyc.cycleGraph_le ⟨?_, ?_⟩
  · rw [hcyc.cycleGraph_vertexSet]
    exact hVsub
  · intro Q x y hlink
    simp only [Graph.cycleGraph, Graph.pathGraphOf_isLink]
    refine ⟨hEsub Q hlink.1, hlink, ?_, ?_⟩ <;> rw [hcyc.walkVertices_round]
    exacts [hVsub hlink.left_mem, hVsub hlink.right_mem]

/-- **The part of a polygonal overlay on the boundary of one of its squares is 2-connected.**
It is a cycle through at least four vertices — the corners — so
`Graph.IsLongCycle.isTwoConnected` finishes. -/
theorem squareGraph_isTwoConnected (hnd : ∀ P ∈ pieces, P.Nondeg)
    (hEnds : EndsAreCut pieces points) (hMeets : MeetsAreCut pieces points) (hr : 0 < r)
    (hsub : ∀ P ∈ squarePieces c r, P ∈ pieces) :
    (squareGraph pieces points c r).IsTwoConnected := by
  obtain ⟨e, u, v, D, w, hlong, heq⟩ :=
    exists_isLongCycle_squareGraph hnd hEnds hMeets hr hsub
  exact heq ▸ hlong.isTwoConnected

/-- **`Schoenflies.SquaresTwoConnected`, discharged.**  Substituting this into
`Schoenflies.exists_face_of_notMem_arc` makes `thm:arc-complement`, `lem:accessible-dense` and
`thm:jordan` without an auxiliary separation hypothesis. -/
theorem squaresTwoConnected : SquaresTwoConnected :=
  fun _ _ hnd hEnds hMeets _ _ hr hsub =>
    squareGraph_isTwoConnected hnd hEnds hMeets hr hsub

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/SquareCycle.lean ======
