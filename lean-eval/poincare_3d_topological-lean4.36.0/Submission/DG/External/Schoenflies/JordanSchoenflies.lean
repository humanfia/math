-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/Schoenflies/Windows.lean, DifferentialGeometry/External/Schoenflies/LimitMap.lean, DifferentialGeometry/External/Schoenflies/StageTower.lean, DifferentialGeometry/External/Schoenflies/SourceJoining.lean, DifferentialGeometry/External/Schoenflies/QuantitativeForwardStages.lean, DifferentialGeometry/External/Schoenflies/QuantitativeRecursion.lean, DifferentialGeometry/External/Schoenflies/InitialOuterCycle.lean, DifferentialGeometry/External/Schoenflies/InitialGenerated.lean, DifferentialGeometry/External/Schoenflies/InteriorHomeomorphism.lean, DifferentialGeometry/External/Schoenflies/BoundaryAnchors.lean, DifferentialGeometry/External/Schoenflies/JordanSchoenflies.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.Schoenflies.GridAttach
import Submission.DG.External.Schoenflies.JordanClosed
import Submission.DG.External.Schoenflies.CellulationInvariants
import Submission.DG.External.Schoenflies.BoundaryContinuity2
import Submission.DG.External.Schoenflies.StageTransition
import Submission.DG.External.Schoenflies.OverlayExtension
import Submission.DG.External.Schoenflies.FiniteTransferTarget
import Submission.DG.External.Schoenflies.InitialPairFixed
import Submission.DG.External.Schoenflies.FiniteTransfer

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/Schoenflies/Windows.lean ======
section


/-!
# The local windows `W_n(p)` of the stage recursion

The paragraph of `jordan_schoenflies.tex` between `thm:finite-transfer` and
`prop:local-grid-attachment` fixes, for each `p ∈ D` and each `n`,

```
r(p)   = dist_∞(p, C),
s_n(p) = r(p) - min(r(p)/2, ε_n),
W_n(p) = { x : ‖x - p‖_∞ ≤ s_n(p) },
```

and records `0 < s_n(p) < r(p)`, `r(p) - s_n(p) ≤ ε_n`, and `W_n(p) ⊆ D`. Those four lines and
the arithmetic that `prop:shrinking-stars` performs on them are all this module contains. It is
entirely metric: no cell structure, no graph, nothing from Part II. That is deliberate — the
window bookkeeping is the one part of the quantitative refinement that can be finished before
the recursion it serves exists, and getting the constants wrong later, inside a proof that also
has to manage cellulations, is expensive.

## Why an ℓ^∞ distance-to-a-set had to be built

`Plane` carries the Euclidean metric, so `Metric.infDist` is the *Euclidean* distance to a set
and `Schoenflies.Plane.supDist` is a bare two-argument function with no set version.
`Schoenflies.supRadius` is the ℓ^∞ distance to a compact set, defined as the infimum of the
attained values. Everything the blueprint uses of it is here: it is attained
(`exists_supRadius_eq`), it is positive off the set (`supRadius_pos`), it is 1-Lipschitz in the
ℓ^∞ metric (`supRadius_le_add`, `abs_supRadius_sub_le`) — *"the distance-to-`C` function is
1-Lipschitz in the ℓ^∞ metric"* — and the open ℓ^∞ ball of radius `r(p)` about a point of the
Jordan domain lies in the Jordan domain (`openSquare_supRadius_subset_inside`), which is the
blueprint's *"since `C = ∂D`, the open axis-parallel square of radius `r(p)` centred at `p`
lies in `D`"*.

The last one is not proved through `C = ∂D` but through the component characterisation: the
square is convex, hence connected, and misses `C` by the very definition of `r(p)`, so it lies
in the connected component of `Cᶜ` containing `p` — which is `inside C` by `thm:jordan`.

## What `prop:shrinking-stars` extracts from this

`Schoenflies.mem_openWindow_of_supDist_lt` is the whole first half of that proof's arithmetic,
with the blueprint's constants:

> Fix `x ∈ D` and put `d = dist_∞(x, C) > 0`. Choose `b ∈ B` with `‖b - x‖_∞ < d/8` … Since
> `r(·)` is 1-Lipschitz, `r(b) ≥ r(x) - ‖b - x‖_∞ > 7d/8`. Consequently
> `s_n(b) ≥ r(b) - ε_n > 3d/4`. Because `‖b - x‖_∞ < d/8`, the point `x` lies in the interior
> of `W_n(b)`.

Nothing here mentions the enumeration `b_1, b_2, …` of `B = ℚ² ∩ D` or the sequence
`ε_n = 2^{-n}`; `windowRadius` takes `ε` as a parameter, so the recursion may pick the sequence.
`Schoenflies.exists_mem_rat_supDist_lt` is the one fact about `B` the proof uses — that a dense
subset of the plane supplies a `b` as close to `x` as asked, inside `D`.

## Blueprint

* `Schoenflies.supRadius`, `.exists_supRadius_eq`, `.supRadius_le`, `.supRadius_nonneg`,
  `.supRadius_pos`, `.notMem_of_supDist_lt_supRadius` — `r(p) = dist_∞(p, C)`.
* `Schoenflies.supRadius_le_add`, `.abs_supRadius_sub_le` — *"the distance-to-`C` function is
  1-Lipschitz in the ℓ^∞ metric"*.
* `Schoenflies.openSquare_supRadius_subset_inside` — *"since `C = ∂D`, the open axis-parallel
  square of radius `r(p)` centred at `p` lies in `D`"*.
* `Schoenflies.windowRadius`, `Schoenflies.window`, `Schoenflies.openWindow` — `s_n(p)`,
  `W_n(p)`, and its interior.
* `Schoenflies.windowRadius_pos`, `.windowRadius_lt_supRadius`, `.sub_windowRadius_le`,
  `.window_subset_inside` — the three displayed inequalities and `W_n(p) ⊆ D`.
* `Schoenflies.mem_openWindow_of_supDist_lt` — the arithmetic of `prop:shrinking-stars`.
* `Schoenflies.exists_mem_rat_supDist_lt` — the only property of `B = ℚ² ∩ D` used.
* `Schoenflies.recur`, `.exists_le_recur_eq` — *"a sequence in which every point of `B` occurs
  infinitely often"*, and the consequence `prop:shrinking-stars` uses.
* `Schoenflies.tendsto_two_pow_neg`, `.two_pow_neg_pos` — `ε_n = 2^{-n}`.
-/

open Filter Metric Set

namespace Schoenflies

variable {C U : Set Plane} {p q x b : Plane} {r ε δ : ℝ}

/-! ### One missing fact about `supDist`

`Schoenflies/Square.lean` has the ℓ^∞ norm, the ℓ^∞ distance, the triangle inequality and the
two comparisons with the Euclidean norm, but not that `supDist` separates points. It is needed
once below, to see that `r(p) > 0` off a compact set. **It belongs in `Square.lean`**; it is
here because this is its first use. -/

/-- The ℓ^∞ distance separates points. -/
theorem Plane.eq_of_supDist_eq_zero (h : Plane.supDist p q = 0) : p = q := by
  have hle : ‖p - q‖ ≤ Real.sqrt 2 * Plane.supNorm (p - q) := Plane.norm_le_sqrt_two_mul_supNorm _
  rw [show Plane.supNorm (p - q) = Plane.supDist p q from rfl, h, mul_zero] at hle
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hle (norm_nonneg _)))

/-! ### The ℓ^∞ distance to a compact set -/

/-- **`r(p) = dist_∞(p, C)`**, the ℓ^∞ distance from a point to a set.

Defined as the infimum of the attained values rather than through `Metric.infDist`, which is
the *Euclidean* distance: `Plane` carries the Euclidean metric and the blueprint's windows are
axis-parallel squares. On a compact nonempty set the infimum is attained
(`exists_supRadius_eq`), which is all that is ever used. -/
noncomputable def supRadius (C : Set Plane) (p : Plane) : ℝ := sInf (Plane.supDist p '' C)

theorem supDist_continuousOn (p : Plane) : Continuous (Plane.supDist p) :=
  continuous_supNorm.comp (continuous_const.sub continuous_id)

/-- The ℓ^∞ distance to a nonempty compact set is attained. -/
theorem exists_supRadius_eq (hC : IsCompact C) (hCne : C.Nonempty) (p : Plane) :
    ∃ q ∈ C, supRadius C p = Plane.supDist p q ∧
      ∀ z ∈ C, Plane.supDist p q ≤ Plane.supDist p z := by
  obtain ⟨q, hqC, hmin⟩ := hC.exists_isMinOn hCne (supDist_continuousOn p).continuousOn
  have hle : ∀ z ∈ C, Plane.supDist p q ≤ Plane.supDist p z := fun z hz => isMinOn_iff.1 hmin z hz
  refine ⟨q, hqC, ?_, hle⟩
  refine IsLeast.csInf_eq ⟨⟨q, hqC, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hle z hz

/-- Every point of the set is at least `r(p)` away, in the ℓ^∞ metric. -/
theorem supRadius_le (hC : IsCompact C) (hCne : C.Nonempty) (p : Plane) (hq : q ∈ C) :
    supRadius C p ≤ Plane.supDist p q := by
  obtain ⟨z, -, heq, hmin⟩ := exists_supRadius_eq hC hCne p
  rw [heq]; exact hmin q hq

theorem supRadius_nonneg (hC : IsCompact C) (hCne : C.Nonempty) (p : Plane) :
    0 ≤ supRadius C p := by
  obtain ⟨z, -, heq, -⟩ := exists_supRadius_eq hC hCne p
  rw [heq]; exact Plane.supDist_nonneg _ _

/-- Off a compact set the ℓ^∞ distance to it is positive. -/
theorem supRadius_pos (hC : IsCompact C) (hCne : C.Nonempty) (hp : p ∉ C) :
    0 < supRadius C p := by
  obtain ⟨q, hqC, heq, -⟩ := exists_supRadius_eq hC hCne p
  rw [heq]
  rcases (Plane.supDist_nonneg p q).lt_or_eq with h | h
  · exact h
  · exact absurd (Plane.eq_of_supDist_eq_zero h.symm ▸ hqC) hp

/-- A point strictly nearer than `r(p)` is off the set: this is the definition read backwards,
and it is what makes the window miss `C`. -/
theorem notMem_of_supDist_lt_supRadius (hC : IsCompact C) (hCne : C.Nonempty)
    (h : Plane.supDist x p < supRadius C p) : x ∉ C := by
  intro hx
  exact absurd (supRadius_le hC hCne p hx) (not_le.2 (by rwa [Plane.supDist_comm p x]))

/-! ### 1-Lipschitz

*"The distance-to-`C` function is 1-Lipschitz in the ℓ^∞ metric."* Only the one-sided form is
used — `r(b) ≥ r(x) - ‖b - x‖_∞` — but both are recorded. -/

/-- `r(p) ≤ r(q) + ‖p - q‖_∞`. -/
theorem supRadius_le_add (hC : IsCompact C) (hCne : C.Nonempty) (p q : Plane) :
    supRadius C p ≤ supRadius C q + Plane.supDist p q := by
  obtain ⟨z, hzC, heq, -⟩ := exists_supRadius_eq hC hCne q
  refine (supRadius_le hC hCne p hzC).trans ?_
  rw [heq, add_comm]
  exact Plane.supDist_triangle p q z

/-- The 1-Lipschitz property in its symmetric form. -/
theorem abs_supRadius_sub_le (hC : IsCompact C) (hCne : C.Nonempty) (p q : Plane) :
    |supRadius C p - supRadius C q| ≤ Plane.supDist p q := by
  rw [abs_sub_le_iff]
  refine ⟨by linarith [supRadius_le_add hC hCne p q], ?_⟩
  have := supRadius_le_add hC hCne q p
  rw [Plane.supDist_comm q p] at this
  linarith

/-! ### The square of radius `r(p)` lies in the domain -/

/-- **"The open axis-parallel square of radius `r(p)` centred at `p` lies in `D`."** The square
is convex, hence connected; it misses `C` because every one of its points is nearer to `p` than
`r(p)`; and it contains `p`. So it lies in the connected component of `Cᶜ` through `p`, which
is `inside C` by `thm:jordan`. -/
theorem openSquare_supRadius_subset_inside (hC : IsCompact C) (hCne : C.Nonempty)
    (hsep : IsSeparating C) (hp : p ∈ inside C) :
    Plane.openSquare p (supRadius C p) ⊆ inside C := by
  have hmiss : Plane.openSquare p (supRadius C p) ⊆ Cᶜ := fun x hx =>
    notMem_of_supDist_lt_supRadius hC hCne hx
  have hmem : p ∈ Plane.openSquare p (supRadius C p) := by
    have hpC : p ∉ C := fun h => (inside_subset_compl hp) h
    simpa [Plane.openSquare, Plane.supDist_self] using supRadius_pos hC hCne hpC
  have := (Plane.convex_openSquare p (supRadius C p)).isPreconnected.subset_connectedComponentIn
    hmem hmiss
  rwa [hsep.connectedComponentIn_eq_inside hp] at this

/-! ### The windows

`windowRadius ε p` is the blueprint's `s_n(p)` with `ε_n` a parameter: the recursion chooses the
sequence, and nothing here needs to know that it is `2^{-n}`. -/

/-- **`s_n(p) = r(p) - min(r(p)/2, ε_n)`.** -/
noncomputable def windowRadius (C : Set Plane) (ε : ℝ) (p : Plane) : ℝ :=
  supRadius C p - min (supRadius C p / 2) ε

/-- **`W_n(p)`**, the closed window. -/
noncomputable def window (C : Set Plane) (ε : ℝ) (p : Plane) : Set Plane :=
  Plane.closedSquare p (windowRadius C ε p)

/-- The interior of the window, which is where `lem:grid-star-estimate` places its point. -/
noncomputable def openWindow (C : Set Plane) (ε : ℝ) (p : Plane) : Set Plane :=
  Plane.openSquare p (windowRadius C ε p)

/-- **`0 < s_n(p)`.** -/
theorem windowRadius_pos (hC : IsCompact C) (hCne : C.Nonempty) (hp : p ∉ C) :
    0 < windowRadius C ε p := by
  have hr := supRadius_pos hC hCne hp
  have : min (supRadius C p / 2) ε ≤ supRadius C p / 2 := min_le_left _ _
  rw [windowRadius]; linarith

/-- **`s_n(p) < r(p)`.** -/
theorem windowRadius_lt_supRadius (hC : IsCompact C) (hCne : C.Nonempty) (hp : p ∉ C)
    (hε : 0 < ε) : windowRadius C ε p < supRadius C p := by
  have hr := supRadius_pos hC hCne hp
  have : 0 < min (supRadius C p / 2) ε := lt_min (by linarith) hε
  rw [windowRadius]; linarith

/-- **`r(p) - s_n(p) ≤ ε_n`.** -/
theorem sub_windowRadius_le (C : Set Plane) (ε : ℝ) (p : Plane) :
    supRadius C p - windowRadius C ε p ≤ ε := by
  rw [windowRadius]
  simp

/-- The lower bound `s_n(p) ≥ r(p) - ε_n`, which is the form `prop:shrinking-stars` uses. -/
theorem le_windowRadius (C : Set Plane) (ε : ℝ) (p : Plane) :
    supRadius C p - ε ≤ windowRadius C ε p := by
  have := sub_windowRadius_le C ε p; linarith

/-- **`W_n(p) ⊆ D`**: the closed window sits strictly inside the square of radius `r(p)`. -/
theorem window_subset_inside (hC : IsCompact C) (hCne : C.Nonempty) (hsep : IsSeparating C)
    (hp : p ∈ inside C) (hε : 0 < ε) : window C ε p ⊆ inside C := by
  have hpC : p ∉ C := fun h => (inside_subset_compl hp) h
  refine subset_trans (fun x hx => ?_) (openSquare_supRadius_subset_inside hC hCne hsep hp)
  exact lt_of_le_of_lt hx (windowRadius_lt_supRadius hC hCne hpC hε)

/-! ### The arithmetic of `prop:shrinking-stars` -/

/-- **The window-catching estimate.** If `b` is within `d/8` of `x` in the ℓ^∞ metric and the
mesh parameter `ε` is below `d/8`, where `d = dist_∞(x, C)`, then `x` lies in the *interior* of
the window `W(b)`.

This is the displayed chain of the proof of `prop:shrinking-stars`: `r(b) > 7d/8` by
1-Lipschitzness, hence `s(b) ≥ r(b) - ε > 3d/4`, and `‖b - x‖_∞ < d/8 < 3d/4`. -/
theorem mem_openWindow_of_supDist_lt (hC : IsCompact C) (hCne : C.Nonempty)
    (hbx : Plane.supDist b x < supRadius C x / 8) (hε : ε < supRadius C x / 8) :
    x ∈ openWindow C ε b := by
  set d := supRadius C x with hd
  -- `r(b) ≥ r(x) - ‖b - x‖_∞ > 7d/8`.
  have hlip : d ≤ supRadius C b + Plane.supDist x b := supRadius_le_add hC hCne x b
  rw [Plane.supDist_comm x b] at hlip
  have hrb : 7 * d / 8 < supRadius C b := by linarith
  -- `s(b) ≥ r(b) - ε > 7d/8 - d/8 = 3d/4`.
  have hsb : 3 * d / 4 < windowRadius C ε b :=
    lt_of_lt_of_le (by linarith) (le_windowRadius C ε b)
  -- and `x` is within `d/8` of `b`.
  have hxb : Plane.supDist x b < d / 8 := by rwa [Plane.supDist_comm x b]
  have hdpos : 0 < d := by linarith [Plane.supDist_nonneg b x]
  show Plane.supDist x b < windowRadius C ε b
  exact lt_trans hxb (by linarith)

/-! ### The two sequences the recursion fixes

*"Choose a sequence `b_1, b_2, …` in which every point of `B` occurs infinitely often, and put
`ε_n = 2^{-n}`."* Both are here, each with the one property `prop:shrinking-stars` uses: every
value of the enumeration recurs at arbitrarily large indices, and the mesh sequence is null. -/

/-- **An enumeration in which every value of `f` occurs infinitely often.** Cantor pairing, read
off the first component: the value `f k` reappears at `Nat.pair k m` for every `m`. -/
def recur {α : Type*} (f : ℕ → α) (n : ℕ) : α := f (Nat.unpair n).1

/-- **"The point `b` occurs at arbitrarily large indices."** This is the step of
`prop:shrinking-stars` that lets the mesh parameter be taken as small as the point requires: the
window centre is fixed first, and only then is a late enough stage chosen. -/
theorem exists_le_recur_eq {α : Type*} (f : ℕ → α) (k N : ℕ) :
    ∃ n, N ≤ n ∧ recur f n = f k :=
  ⟨Nat.pair k N, Nat.right_le_pair k N, by rw [recur, Nat.unpair_pair]⟩

/-- **`ε_n = 2^{-n}` is a null sequence.** -/
theorem tendsto_two_pow_neg :
    Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))

theorem two_pow_neg_pos (n : ℕ) : 0 < ((2 : ℝ) ^ n)⁻¹ := by positivity

/-- The only property of `B = ℚ² ∩ D` that `prop:shrinking-stars` uses: an open set contains
points of a dense subset of the plane as close to any of its points as asked. -/
theorem exists_mem_rat_supDist_lt {B : Set Plane} (hB : Dense B) (hU : IsOpen U)
    (hx : x ∈ U) (hδ : 0 < δ) : ∃ b ∈ B, b ∈ U ∧ Plane.supDist b x < δ := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨b, hbB, hbmem⟩ :=
    hB.exists_mem_open Metric.isOpen_ball ⟨x, mem_ball_self (lt_min hρ hδ)⟩
  refine ⟨b, hbB, hball (ball_subset_ball (min_le_left _ _) hbmem), ?_⟩
  refine lt_of_le_of_lt (Plane.supNorm_le_norm _) ?_
  rw [← dist_eq_norm]
  exact lt_of_lt_of_le (mem_ball.1 hbmem) (min_le_right _ _)

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/Windows.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/LimitMap.lean ======
section


/-!
# The limit homeomorphism of the interiors

The blueprint opens this section with a sentence that is an instruction to the formalizer: "We
now forget how the decompositions were constructed and use only their nesting, matching, and
shrinking properties." This module takes it literally. `LimitTower` is a structure recording
exactly those properties — a sequence of matched cell structures with two realizations each, a
`Realization.Refines` instance between consecutive stages on each side sharing one parent map,
nested skeleton homeomorphisms, and the two shrinking hypotheses of `prop:shrinking-stars` — and
everything from the definition of `F` to `prop:interior-homeomorphism` is proved against it.
Nothing below mentions a mesh, a grid, or a constructor. The still-open construction has to
produce one `LimitTower`; none of the analysis waits for it.

## What is *not* a field

Three things the task list expected to appear as hypotheses turned out to be derivable and are
therefore proved here rather than assumed.

* **`lem:outer-incidence`.** `docs/ROADMAP.md` records it as done in `CombinatorialInvariance.lean`
  under `outerEdge_face_corresponds`; that is a different statement (assertion (vi) of
  `lem:cellulation-invariants`, transported). The real `lem:outer-incidence` — `closure σ` meets
  `C` iff some outer cell is a subcell of `σ` iff `closure σ'` meets `S` — is proved below as
  `Realization.IsCellDecomposition.closure_cell_meets_outer_iff` and, for stars,
  `LimitTower.star_meets_bdry_iff`. The one geometric input it needs is
  `Realization.outerSet_eq_iUnion_cell`: the realized outer cycle is exactly the union of the
  open cells of the outer cells, which is a consequence of the two `Realization` clauses
  `cell_vertex` and `cell_edge` and holds for any subcomplex.
* **Assertion (vii) of `lem:cellulation-invariants`** (every 2-cell boundary a Jordan curve with
  the open cell its bounded region). The limit argument was expected to need it, through
  assertion (viii). It does not: the only use is "a 2-cell is not a proper subcell of a 2-cell",
  and that is `CombInvariants.face_maximal`, which is already an inductive invariant on `main`.
  There is therefore no field for (vii) and no dependency on it.
* **`prop:target-skeleton-dense`.** The blueprint's surjectivity proof goes through the density
  of the target skeleton and a compactness argument in `C ∪ D`. That is not needed: the sets
  `⋂ₙ St_{Γₙ}(car_{Γ'ₙ}(y))` — the *source* stars of the *target* carriers of `y` — are a nested
  sequence of nonempty compacts, and any point of their intersection is already a preimage of
  `y`. `prop:target-skeleton-dense` is proved anyway, because the boundary-continuity module
  cites it, but it is not on the critical path to `prop:F-surjective`.

## The two shrinking hypotheses are not symmetric

`prop:shrinking-stars` gives *pointwise* convergence of the source star diameters and *uniform*
convergence of the target ones. The asymmetry is real and is used: `F` is defined, and continuous,
on the whole closed domain (only the uniform bound enters), whereas injectivity and the continuity
of the inverse hold on the open region (they need the pointwise bound at a point of `D`).

One hypothesis that the blueprint does not state is carried throughout: the closed domains are
bounded. It is not optional — `Metric.diam` is `0` on an unbounded set, so without it the star
diameter bounds are false rather than weak — and it is trivially true for a closed Jordan domain.

## Blueprint

All of the following live in `Schoenflies.CellStructure`.

* `LimitTower` — the abstraction of the head of the section: "we now forget how the
  decompositions were constructed and use only their nesting, matching, and shrinking
  properties".
* The definition of `F` (tex "The limit homeomorphism of the interiors") —
  `LimitTower.F`, with `LimitTower.iInter_tgtStar_eq` its characterisation
  (`lem:nested-compact` applied to the nested stars `LimitTower.tgtStar`),
  `LimitTower.F_mem_tgtStar` and `LimitTower.eq_F_of_mem_iInter`.
* `lem:outer-incidence` — `Realization.IsCellDecomposition.closure_cell_meets_outer_iff` and
  `Realization.IsCellDecomposition.star_meets_outer_iff`, with the matched form the limit
  argument cites, `LimitTower.star_meets_bdry_iff`. Their geometric input is
  `Realization.outerSet_eq_iUnion_cell`.
* `prop:skeleton-agreement` — `LimitTower.F_eq_skelHomeo`.
* `prop:F-continuous` — `LimitTower.continuousOn_F`, on the *closed* domain.
* `prop:image-interior` — `LimitTower.F_mem_region'`.
* `prop:F-injective` — `LimitTower.injOn_F`.
* `prop:target-skeleton-dense` — `LimitTower.exists_mem_tgt_skeletonSet`.
* `prop:F-surjective` — `LimitTower.exists_mem_region_F_eq`, through `LimitTower.preStar` and
  `LimitTower.F_eq_of_mem_iInter_preStar`.
* `lem:exact-cell-correspondence` — `LimitTower.image_cell`, with the corollary the inverse
  argument actually uses, `LimitTower.tgt_carrier_F`.
* `prop:inverse-continuous` — `LimitTower.continuousOn_inv`, on the explicit inverse
  `LimitTower.inv`.
* `prop:interior-homeomorphism` — `LimitTower.isHomeoOn_F` and, with the skeleton clause,
  `LimitTower.interior_homeomorphism`; in the `Schoenflies.IsHomeoOn` shape that `Endgame.lean`
  and the boundary-continuity module consume.
* `lem:cell-neighborhood` is used, not restated: it is
  `Realization.IsCellDecomposition.sub_carrier_of_mem_cellNbhd` in `RefinementStars.lean`, and
  the cross-realization form the limit map needs is
  `LimitTower.tgtStar_subset_of_mem_cellNbhd`.
-/

open Set Metric Bornology Filter
open scoped Graph

namespace Schoenflies

namespace CellStructure

variable {γ : Type*} {S : CellStructure γ}

/-! ### The realized skeleton and outer cycle, cell by cell

`Realization.skeletonSet` and `Realization.outerSet` are defined as point sets of drawn graphs.
The limit argument needs them as unions of *open cells*, because that is the form in which they
interact with `IsCellDecomposition`: "the carrier of any point of `C` is an outer cell" is the
first sentence of the blueprint's proof of `lem:outer-incidence`, and it is exactly this
rewriting. -/

/-- Every outer cell is a cell. -/
theorem outerCells_subset_cells : S.outerCells ⊆ S.cells := by
  rintro κ (hv | he)
  · exact S.mem_cells_of_mem_vertexSet (S.outerGraph_le.vertexSet_mono hv)
  · exact S.mem_cells_of_mem_edgeSet (S.outerGraph_le.edgeSet_mono he)

/-- A cell that is neither a 0-cell nor a 1-cell of the skeleton is a 2-cell — the three
collections exhaust `cells`. -/
theorem mem_faces_of_notMem_skel {σ : γ} (hσ : σ ∈ S.cells) (h : σ ∉ V(S.skel) ∪ E(S.skel)) :
    σ ∈ S.faces := by
  rcases hσ with hσ | hσ
  · exact absurd hσ h
  · exact hσ

/-- A proper subcell of a 2-cell is a 0- or 1-cell: nothing but the 2-cell itself is a 2-cell
below it. -/
theorem mem_skel_of_sub_face (hS : S.CombInvariants) {σ F : γ}
    (hσ : σ ∈ S.cells) (hsub : S.sub σ F) (hne : σ ≠ F) : σ ∈ V(S.skel) ∪ E(S.skel) := by
  rcases hσ with hσ | hσ
  · exact hσ
  · exact absurd (hS.face_maximal hσ hsub).symm hne

/-- A 2-cell is never an outer cell: outer cells are 0- and 1-cells of the skeleton. -/
theorem notMem_outerCells_of_mem_faces {F : γ} (hF : F ∈ S.faces) : F ∉ S.outerCells := by
  rintro (hv | he)
  · exact S.faces_ne_vertexSet hF (S.outerGraph_le.vertexSet_mono hv) rfl
  · exact S.faces_ne_edgeSet hF (S.outerGraph_le.edgeSet_mono he) rfl

/-- A **nonboundary edge** — assertion (iii) of `lem:cellulation-invariants` produces one on every
2-cell boundary — is not an outer cell. -/
theorem notMem_outerCells_of_nonboundary_edge {f : γ} (hf : f ∈ E(S.skel))
    (h : f ∉ E(S.outerGraph)) : f ∉ S.outerCells := by
  rintro (hv | he)
  · exact S.vertexSet_ne_edgeSet (S.outerGraph_le.vertexSet_mono hv) hf rfl
  · exact h he

namespace Realization

variable (R : S.Realization)

/-- The realized point set of a subcomplex of the skeleton is the union of the open cells of its
0- and 1-cells. A drawn edge is its open cell together with the two 0-cells at its ends, and
those ends belong to the subcomplex whenever the edge does. -/
theorem pointSet_map_eq_iUnion_cell {H : Graph γ γ} (hH : H ≤ S.skel) :
    Graph.pointSet (H.map R.pos) R.drawing = ⋃ κ ∈ V(H) ∪ E(H), R.cell κ := by
  refine Set.Subset.antisymm (fun z hz => ?_) (Set.iUnion₂_subset fun κ hκ => ?_)
  · rcases hz with hz | hz
    · -- a drawn 0-cell
      rw [Graph.vertexSet_map] at hz
      obtain ⟨v, hv, rfl⟩ := hz
      exact Set.mem_biUnion (Or.inl hv)
        (by rw [R.cell_vertex (hH.vertexSet_mono hv)]; rfl)
    · -- a point of a drawn 1-cell: either interior to it, or one of its two ends
      rw [Graph.edgeSet_map] at hz
      obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hz
      obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
      by_cases hend : z ∈ ({R.pos a, R.pos b} : Set Plane)
      · rcases hend with rfl | rfl
        · exact Set.mem_biUnion (Or.inl hl.left_mem)
            (by rw [R.cell_vertex (hH.vertexSet_mono hl.left_mem)]; rfl)
        · exact Set.mem_biUnion (Or.inl hl.right_mem)
            (by rw [R.cell_vertex (hH.vertexSet_mono hl.right_mem)]; rfl)
      · exact Set.mem_biUnion (Or.inr he) (by rw [R.cell_edge (hl.mono hH)]; exact ⟨hze, hend⟩)
  · rcases hκ with hv | he
    · rw [R.cell_vertex (hH.vertexSet_mono hv)]
      exact Set.singleton_subset_iff.2 (Graph.vertexSet_subset_pointSet
        (by rw [Graph.vertexSet_map]; exact ⟨κ, hv, rfl⟩))
    · obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
      rw [R.cell_edge (hl.mono hH)]
      exact Set.Subset.trans Set.sdiff_subset
        (Graph.edgeArc_subset_pointSet (by rw [Graph.edgeSet_map]; exact he))

/-- **The realized 1-skeleton is the union of the open 0- and 1-cells.** -/
theorem skeletonSet_eq_iUnion_cell :
    R.skeletonSet = ⋃ κ ∈ V(S.skel) ∪ E(S.skel), R.cell κ :=
  R.pointSet_map_eq_iUnion_cell le_rfl

/-- **The realized outer cycle is the union of the open outer cells.** This is the sentence "`C`
is exactly the union of the outer vertices and the open outer edges" at the head of the
blueprint's proof of `lem:outer-incidence`. -/
theorem outerSet_eq_iUnion_cell : R.outerSet = ⋃ κ ∈ S.outerCells, R.cell κ :=
  R.pointSet_map_eq_iUnion_cell S.outerGraph_le

variable {R}

theorem cell_subset_outerSet {κ : γ} (hκ : κ ∈ S.outerCells) : R.cell κ ⊆ R.outerSet := by
  rw [R.outerSet_eq_iUnion_cell]; exact Set.subset_biUnion_of_mem hκ

namespace IsCellDecomposition

variable {R : S.Realization} {D : Set Plane} {σ τ : γ} {x : Plane}

/-- Off the outer cycle, the open cell of a cell that is not an outer cell. Open cells are
disjoint and the outer cycle is the union of the outer ones, so a cell's open part misses the
outer cycle exactly when the cell is not outer. -/
theorem cell_disjoint_outerSet (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells)
    (hout : σ ∉ S.outerCells) : Disjoint (R.cell σ) R.outerSet := by
  rw [R.outerSet_eq_iUnion_cell, Set.disjoint_iUnion₂_right]
  intro κ hκ
  exact h.disjoint hσ (outerCells_subset_cells hκ) (fun hcon => hout (hcon ▸ hκ))

/-- An open cell is disjoint from the union of the open cells of any collection of cells not
containing it. This is how `IsCellDecomposition` sees the realized skeleton and the realized
outer cycle, once those have been rewritten as unions of open cells. -/
theorem cell_disjoint_biUnion (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells) {K : Set γ}
    (hK : K ⊆ S.cells) (hnot : σ ∉ K) : Disjoint (R.cell σ) (⋃ κ ∈ K, R.cell κ) := by
  rw [Set.disjoint_iUnion₂_right]
  exact fun κ hκ => h.disjoint hσ (hK hκ) fun hcon => hnot (hcon ▸ hκ)

/-- **An open 2-cell never meets the realized skeleton.** -/
theorem cell_disjoint_skeletonSet (h : R.IsCellDecomposition D) {F : γ} (hF : F ∈ S.faces) :
    Disjoint (R.cell F) R.skeletonSet := by
  rw [R.skeletonSet_eq_iUnion_cell]
  refine h.cell_disjoint_biUnion (S.mem_cells_of_mem_faces hF) (fun κ hκ => ?_) ?_
  · rcases hκ with hv | he
    exacts [S.mem_cells_of_mem_vertexSet hv, S.mem_cells_of_mem_edgeSet he]
  · rintro (hv | he)
    exacts [S.faces_ne_vertexSet hF hv rfl, S.faces_ne_edgeSet hF he rfl]

/-- The realized skeleton lies in the closed domain. -/
theorem skeletonSet_subset_domain (h : R.IsCellDecomposition D) : R.skeletonSet ⊆ D := by
  rw [R.skeletonSet_eq_iUnion_cell]
  refine Set.iUnion₂_subset fun κ hκ => h.cell_subset_domain ?_
  rcases hκ with hv | he
  exacts [S.mem_cells_of_mem_vertexSet hv, S.mem_cells_of_mem_edgeSet he]

/-- **The closed star of a 2-cell is its own closed cell.** By `lem:star-face-mesh` a closed star
is the union of the closed 2-cells above the cell, and `CombInvariants.face_maximal` says the
only 2-cell above a 2-cell is itself. This is the step the blueprint attributes to assertion
(viii) of `lem:cellulation-invariants`, and it needs neither (vii) nor openness of the open
2-cell. -/
theorem star_face_eq_closure (h : R.IsCellDecomposition D) (hS : S.CombInvariants) {F : γ}
    (hF : F ∈ S.faces) : R.star F = closure (R.cell F) := by
  rw [h.star_eq_faces hS (S.mem_cells_of_mem_faces hF)]
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun T hT => ?_)
    (Set.subset_biUnion_of_mem (u := fun T => closure (R.cell T))
      (show F ∈ {T | T ∈ S.faces ∧ S.sub F T} from
        ⟨hF, h.sub_refl (S.mem_cells_of_mem_faces hF)⟩))
  exact (congrArg (fun c => closure (R.cell c)) (hS.face_maximal hF hT.2)).le

/-- The carrier of a point of the realized outer cycle is an outer cell. -/
theorem carrier_mem_outerCells [Nonempty γ] (h : R.IsCellDecomposition D)
    (hx : x ∈ R.outerSet) : R.carrier x ∈ S.outerCells := by
  rw [R.outerSet_eq_iUnion_cell] at hx
  obtain ⟨κ, hκ, hxκ⟩ := Set.mem_iUnion₂.1 hx
  rwa [h.carrier_eq (outerCells_subset_cells hκ) hxκ]

/-- **`lem:outer-incidence`**, the closed-cell form: a closed cell meets the realized outer cycle
exactly when some outer cell is one of its subcells. The middle condition is a statement of the
abstract structure alone, which is what makes the equivalence transfer between the two
realizations with nothing to transport. -/
theorem closure_cell_meets_outer_iff (h : R.IsCellDecomposition D) (hτ : τ ∈ S.cells) :
    (closure (R.cell τ) ∩ R.outerSet).Nonempty ↔ ∃ κ ∈ S.outerCells, S.sub κ τ := by
  constructor
  · rintro ⟨p, hpτ, hpout⟩
    rw [R.outerSet_eq_iUnion_cell] at hpout
    obtain ⟨κ, hκ, hpκ⟩ := Set.mem_iUnion₂.1 hpout
    exact ⟨κ, hκ, h.sub_of_mem (outerCells_subset_cells hκ) hτ hpκ hpτ⟩
  · rintro ⟨κ, hκ, hsub⟩
    obtain ⟨z, hz⟩ := h.nonempty (outerCells_subset_cells hκ)
    exact ⟨z, h.subset_closure (outerCells_subset_cells hκ) hτ hsub hz, cell_subset_outerSet hκ hz⟩

/-- **`lem:outer-incidence`**, the star form: a closed star meets the realized outer cycle
exactly when some supercell of the cell has an outer subcell. -/
theorem star_meets_outer_iff (h : R.IsCellDecomposition D)
    (hS : S.CombInvariants) (σ : γ) :
    (R.star σ ∩ R.outerSet).Nonempty ↔ ∃ τ, S.sub σ τ ∧ ∃ κ ∈ S.outerCells, S.sub κ τ := by
  constructor
  · rintro ⟨p, hpstar, hpout⟩
    obtain ⟨τ, hτ, hpτ⟩ := mem_star_iff.1 hpstar
    exact ⟨τ, hτ, (h.closure_cell_meets_outer_iff (hS.sub_mem_right hτ)).1 ⟨p, hpτ, hpout⟩⟩
  · rintro ⟨τ, hτ, hex⟩
    obtain ⟨p, hpτ, hpout⟩ := (h.closure_cell_meets_outer_iff (hS.sub_mem_right hτ)).2 hex
    exact ⟨p, closure_cell_subset_star hτ hpτ, hpout⟩

end IsCellDecomposition

end Realization

/-! ### The tower of matched cellulations

Every field below is an obligation on whoever eventually constructs the sequence of
decompositions, and there is nothing here that the limit argument does not use. -/

/-- **The nesting, matching and shrinking properties of a sequence of matched cellulations**, and
nothing else. The blueprint's "we now forget how the decompositions were constructed" is this
structure.

`str n` is the stage-`n` abstract matched cell structure; `src n` and `tgt n` are its two
realizations, in the closed Jordan domain `dom` and in the closed square `dom'`; `skelHomeo n` is
the stage-`n` skeleton homeomorphism `g_n`. Consecutive stages are related by a pair of
`Realization.Refines` instances **sharing one parent map** `par n` — that sharing is
`lem:refinement-compatibility`(c), "corresponding cells have corresponding parents", under the
representation of `CombinatorialInvariance.lean`, where cells are abstract names.

The shrinking clauses are `prop:shrinking-stars`, and they are deliberately asymmetric, exactly
as the blueprint states them: the *target* star diameters are bounded uniformly by a null
sequence `eps`, while the *source* star diameters are only assumed to tend to zero pointwise, and
only at points of the open region. -/
structure LimitTower (γ : Type*) [Nonempty γ] where
  /-- The stage-`n` abstract matched cell structure. -/
  str : ℕ → CellStructure γ
  /-- The source realization, in the closed Jordan domain. -/
  src : ∀ n, (str n).Realization
  /-- The target realization, in the closed square. -/
  tgt : ∀ n, (str n).Realization
  /-- The stage-`n` skeleton homeomorphism `g_n`. -/
  skelHomeo : ∀ n, SkeletonHomeo (src n) (tgt n)
  /-- The composite parent map from stage `n + 1` to stage `n`, shared by the two sides. -/
  par : ℕ → γ → γ
  /-- The closed source domain `C ∪ D`. -/
  dom : Set Plane
  /-- The source outer curve `C`. -/
  bdry : Set Plane
  /-- The closed target domain `Q`. -/
  dom' : Set Plane
  /-- The target outer curve `S`. -/
  bdry' : Set Plane
  /-- The uniform target mesh: `2 ε_n` of the blueprint. -/
  eps : ℕ → ℝ
  /-- **Assertions (i) and (ii)** on the source side. -/
  srcDecomp : ∀ n, (src n).IsCellDecomposition dom
  /-- **Assertions (i) and (ii)** on the target side. -/
  tgtDecomp : ∀ n, (tgt n).IsCellDecomposition dom'
  /-- **Assertions (iii), (v), (vi)** and the rest of the combinatorial invariants. -/
  comb : ∀ n, (str n).CombInvariants
  /-- Consecutive source stages refine, along `par n`. -/
  srcRefines : ∀ n, (src (n + 1)).Refines (src n) (par n)
  /-- Consecutive target stages refine, along the *same* `par n`. -/
  tgtRefines : ∀ n, (tgt (n + 1)).Refines (tgt n) (par n)
  /-- The realized source outer cycle is `C`, at every stage. -/
  srcOuterSet : ∀ n, (src n).outerSet = bdry
  /-- The realized target outer cycle is `S`, at every stage. -/
  tgtOuterSet : ∀ n, (tgt n).outerSet = bdry'
  /-- `C ∪ D` is closed. -/
  isClosed_dom : IsClosed dom
  /-- `Q` is closed. -/
  isClosed_dom' : IsClosed dom'
  /-- `C ∪ D` is bounded. Not in the blueprint, and not optional: `Metric.diam` is `0` on an
  unbounded set. -/
  isBounded_dom : IsBounded dom
  /-- `Q` is bounded, for the same reason. -/
  isBounded_dom' : IsBounded dom'
  /-- `D = Int(C)` is open. -/
  isOpen_int : IsOpen (dom \ bdry)
  /-- `Q°` is open. -/
  isOpen_int' : IsOpen (dom' \ bdry')
  /-- The realized source skeletons grow. -/
  skeletonSet_mono : ∀ n, (src n).skeletonSet ⊆ (src (n + 1)).skeletonSet
  /-- **The skeleton maps are nested**: "an edge subdivision leaves the skeleton map unchanged as
  a point map, and a 2-cell split extends it by the chosen homeomorphism on the new ear". -/
  skelHomeo_succ : ∀ n,
    Set.EqOn (skelHomeo (n + 1)).toFun (skelHomeo n).toFun (src n).skeletonSet
  /-- **`prop:shrinking-stars`, the uniform half**: every stage-`n` target star has diameter at
  most `eps n`. -/
  diam_tgtStar_le : ∀ n, ∀ ⦃σ⦄, σ ∈ (str n).cells → diam ((tgt n).star σ) ≤ eps n
  /-- …and `eps` is a null sequence. -/
  tendsto_eps : Tendsto eps atTop (nhds 0)
  /-- **`prop:shrinking-stars`, the pointwise half**: at every point of the open region the
  source star diameters tend to zero. -/
  tendsto_diam_srcStar : ∀ ⦃x⦄, x ∈ dom \ bdry →
    Tendsto (fun n => diam ((src n).star ((src n).carrier x))) atTop (nhds 0)

namespace LimitTower

variable [Nonempty γ] (L : LimitTower γ) {x y z : Plane} {m n : ℕ} {σ : γ}

/-- The open source region `D = Int(C)`. -/
def region : Set Plane := L.dom \ L.bdry

/-- The open target region `Q°`. -/
def region' : Set Plane := L.dom' \ L.bdry'

/-- `St_{Γ'_n}(σ'_n(x))`, written `T_n(x)` in the blueprint: the closed target star of the cell
corresponding to the source carrier of `x`. -/
noncomputable def tgtStar (n : ℕ) (x : Plane) : Set Plane := (L.tgt n).star ((L.src n).carrier x)

/-- `St_{Γ_n}(x)`, the closed source star of the source carrier of `x`. -/
noncomputable def srcStar (n : ℕ) (x : Plane) : Set Plane := (L.src n).star ((L.src n).carrier x)

variable {L}

theorem mem_region_iff : x ∈ L.region ↔ x ∈ L.dom ∧ x ∉ L.bdry := Iff.rfl

theorem mem_region'_iff : x ∈ L.region' ↔ x ∈ L.dom' ∧ x ∉ L.bdry' := Iff.rfl

theorem region_subset_dom : L.region ⊆ L.dom := Set.sdiff_subset

theorem region'_subset_dom' : L.region' ⊆ L.dom' := Set.sdiff_subset

theorem isOpen_region (L : LimitTower γ) : IsOpen L.region := L.isOpen_int

theorem isOpen_region' (L : LimitTower γ) : IsOpen L.region' := L.isOpen_int'

theorem tgtStar_eq (n : ℕ) (x : Plane) :
    L.tgtStar n x = (L.tgt n).star ((L.src n).carrier x) := rfl

theorem srcStar_eq (n : ℕ) (x : Plane) :
    L.srcStar n x = (L.src n).star ((L.src n).carrier x) := rfl

/-- A null real sequence is eventually below any positive bound. Used with `eps` and with the
pointwise source-star diameters. -/
theorem exists_lt_of_tendsto_zero {f : ℕ → ℝ} (h : Tendsto f atTop (nhds 0)) {r : ℝ}
    (hr : 0 < r) : ∃ n, f n < r :=
  (h.eventually (Iio_mem_nhds hr)).exists

/-! #### Stars of the tower -/

theorem srcStar_subset_dom (n : ℕ) (σ : γ) : (L.src n).star σ ⊆ L.dom :=
  ((L.srcDecomp n).star_subset_closure_domain (L.comb n)).trans L.isClosed_dom.closure_subset

theorem tgtStar_subset_dom' (n : ℕ) (σ : γ) : (L.tgt n).star σ ⊆ L.dom' :=
  ((L.tgtDecomp n).star_subset_closure_domain (L.comb n)).trans L.isClosed_dom'.closure_subset

theorem isBounded_tgt_star (n : ℕ) (σ : γ) : IsBounded ((L.tgt n).star σ) :=
  (L.tgtDecomp n).isBounded_star (L.comb n) L.isBounded_dom'

theorem isBounded_src_star (n : ℕ) (σ : γ) : IsBounded ((L.src n).star σ) :=
  (L.srcDecomp n).isBounded_star (L.comb n) L.isBounded_dom

theorem isBounded_srcStar (n : ℕ) (x : Plane) : IsBounded (L.srcStar n x) :=
  isBounded_src_star n _

theorem isBounded_tgtStar (n : ℕ) (x : Plane) : IsBounded (L.tgtStar n x) :=
  isBounded_tgt_star n _

theorem mem_srcStar_self (hx : x ∈ L.dom) (n : ℕ) : x ∈ L.srcStar n x :=
  (L.srcDecomp n).mem_star_carrier hx

theorem tendsto_diam_srcStar_point (hx : x ∈ L.region) :
    Tendsto (fun n => diam (L.srcStar n x)) atTop (nhds 0) :=
  L.tendsto_diam_srcStar hx

/-- **`lem:refinement-compatibility`(b)** at a point: `T_{n+1}(x) ⊆ T_n(x)`. -/
theorem tgtStar_succ_subset (hx : x ∈ L.dom) (n : ℕ) : L.tgtStar (n + 1) x ⊆ L.tgtStar n x :=
  (L.srcRefines n).target_star_subset (L.tgtRefines n) (L.comb (n + 1)) (L.srcDecomp n)
    (L.srcDecomp (n + 1)) hx

theorem tgtStar_antitone (hx : x ∈ L.dom) : Antitone (fun n => L.tgtStar n x) :=
  antitone_nat_of_succ_le (L.tgtStar_succ_subset hx)

theorem tgtStar_nonempty (hx : x ∈ L.dom) (n : ℕ) : (L.tgtStar n x).Nonempty :=
  (L.tgtDecomp n).star_nonempty ((L.srcDecomp n).mem_cells_carrier hx)

theorem isCompact_tgtStar (n : ℕ) (x : Plane) : IsCompact (L.tgtStar n x) :=
  (L.tgtDecomp n).isCompact_star (L.comb n) L.isBounded_dom'

theorem diam_tgtStar (hx : x ∈ L.dom) (n : ℕ) : diam (L.tgtStar n x) ≤ L.eps n :=
  L.diam_tgtStar_le n ((L.srcDecomp n).mem_cells_carrier hx)

theorem tendsto_diam_tgtStar (hx : x ∈ L.dom) :
    Tendsto (fun n => diam (L.tgtStar n x)) atTop (nhds 0) :=
  squeeze_zero (fun _ => diam_nonneg) (L.diam_tgtStar hx) L.tendsto_eps

/-! #### The limit map -/

theorem exists_eq_singleton_iInter_tgtStar (hx : x ∈ L.dom) :
    ∃ p, ⋂ n, L.tgtStar n x = {p} :=
  Plane.eq_singleton_iInter_of_diam_tendsto_zero (L.tgtStar_nonempty hx)
    (fun n => L.isCompact_tgtStar n x) (L.tgtStar_antitone hx) (L.tendsto_diam_tgtStar hx)

open scoped Classical in
/-- **The limit map `F`**: the unique point of `⋂ₙ T_n(x)`. Junk off the closed domain; every
lemma about it carries `x ∈ L.dom`. -/
noncomputable def F (L : LimitTower γ) (x : Plane) : Plane :=
  if h : ∃ p, ⋂ n, L.tgtStar n x = {p} then h.choose else 0

/-- **The characterising property of `F`.** -/
theorem iInter_tgtStar_eq (hx : x ∈ L.dom) : ⋂ n, L.tgtStar n x = {L.F x} := by
  rw [F, dite_eq_left (L.exists_eq_singleton_iInter_tgtStar hx)]
  exact (L.exists_eq_singleton_iInter_tgtStar hx).choose_spec

theorem F_mem_iInter (hx : x ∈ L.dom) : L.F x ∈ ⋂ n, L.tgtStar n x := by
  rw [L.iInter_tgtStar_eq hx]
  exact rfl

theorem F_mem_tgtStar (hx : x ∈ L.dom) (n : ℕ) : L.F x ∈ L.tgtStar n x :=
  Set.mem_iInter.1 (L.F_mem_iInter hx) n

/-- Uniqueness: anything in every `T_n(x)` is `F x`. -/
theorem eq_F_of_mem_iInter (hx : x ∈ L.dom) (hz : ∀ n, z ∈ L.tgtStar n x) : z = L.F x := by
  have : z ∈ ⋂ n, L.tgtStar n x := Set.mem_iInter.2 hz
  rwa [L.iInter_tgtStar_eq hx, Set.mem_singleton_iff] at this

theorem F_mem_dom' (hx : x ∈ L.dom) : L.F x ∈ L.dom' :=
  tgtStar_subset_dom' 0 _ (L.F_mem_tgtStar hx 0)

/-- `F x` is within `eps n` of anything in the stage-`n` target star of `x`. -/
theorem dist_F_le_of_mem_tgtStar (hx : x ∈ L.dom) (hz : z ∈ L.tgtStar n x) :
    dist (L.F x) z ≤ L.eps n :=
  le_trans (dist_le_diam_of_mem (isBounded_tgt_star n _) (L.F_mem_tgtStar hx n) hz)
    (L.diam_tgtStar hx n)

/-! #### Agreement with the finite skeleton maps

The skeleton maps are nested, so `g_n = g_N` on `G_N` for every `n ≥ N`; at each such stage the
skeleton map carries the carrier of `x` onto the corresponding target cell, which sits inside
`T_n(x)`. The intersection of the `T_n(x)` is the single point `F x`. -/

theorem skeletonSet_mono_le (hmn : m ≤ n) : (L.src m).skeletonSet ⊆ (L.src n).skeletonSet := by
  induction n, hmn using Nat.le_induction with
  | base => exact subset_rfl
  | succ n _ ih => exact ih.trans (L.skeletonSet_mono n)

/-- **The skeleton maps are nested**: `g_n = g_m` on `G_m` whenever `m ≤ n`. -/
theorem skelHomeo_eqOn (hmn : m ≤ n) :
    Set.EqOn (L.skelHomeo n).toFun (L.skelHomeo m).toFun (L.src m).skeletonSet := by
  induction n, hmn using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ n hmn ih =>
    intro w hw
    rw [L.skelHomeo_succ n (skeletonSet_mono_le hmn hw), ih hw]

/-- At a stage-`n` skeleton point the skeleton map lands in the stage-`n` target star: the
carrier of `x` is a 0- or 1-cell, and `g_n` carries its open cell onto the target open cell of
the same abstract name. -/
theorem skelHomeo_mem_tgtStar (hx : x ∈ (L.src n).skeletonSet) :
    (L.skelHomeo n).toFun x ∈ L.tgtStar n x := by
  rw [(L.src n).skeletonSet_eq_iUnion_cell] at hx
  obtain ⟨κ, hκ, hxκ⟩ := Set.mem_iUnion₂.1 hx
  have hcells : κ ∈ (L.str n).cells := by
    rcases hκ with hv | he
    exacts [(L.str n).mem_cells_of_mem_vertexSet hv, (L.str n).mem_cells_of_mem_edgeSet he]
  have hgx : (L.skelHomeo n).toFun x ∈ (L.tgt n).cell κ := by
    rw [← (L.skelHomeo n).image_cell hκ]
    exact Set.mem_image_of_mem _ hxκ
  rw [tgtStar_eq, (L.srcDecomp n).carrier_eq hcells hxκ]
  exact Realization.closure_cell_subset_star ((L.tgtDecomp n).sub_refl hcells)
    (_root_.subset_closure hgx)

/-- **`prop:skeleton-agreement`**: `F` agrees with the stage-`N` skeleton map on `G_N ∩ (C ∪ D)`.
Since the skeleton maps are nested, this is the blueprint's `F = g_∞` on `⋃ₙ Gₙ ∩ D` as well. -/
theorem F_eq_skelHomeo (hx : x ∈ (L.src n).skeletonSet) (hxD : x ∈ L.dom) :
    L.F x = (L.skelHomeo n).toFun x := by
  refine (eq_F_of_mem_iInter hxD fun m => ?_).symm
  rcases le_or_gt n m with hnm | hmn
  · rw [← skelHomeo_eqOn hnm hx]
    exact skelHomeo_mem_tgtStar (skeletonSet_mono_le hnm hx)
  · exact tgtStar_antitone hxD hmn.le (skelHomeo_mem_tgtStar hx)

/-! #### Continuity -/

/-- The cross-realization form of `lem:cell-neighborhood` the limit map needs: for `z` in the
stage-`n` source cell neighbourhood of `x`, `T_n(z) ⊆ T_n(x)`. The subcell relation is read in
the source realization and used in the target one; it is a relation of the common abstract
structure, so nothing is transported. -/
theorem tgtStar_subset_of_mem_cellNbhd (hx : x ∈ L.dom) (hzD : z ∈ L.dom)
    (hz : z ∈ (L.src n).cellNbhd x) : L.tgtStar n z ⊆ L.tgtStar n x :=
  (L.tgtDecomp n).star_anti_of_sub (L.comb n) ((L.srcDecomp n).mem_cells_carrier hx)
    ((L.srcDecomp n).mem_cells_carrier hzD)
    ((L.srcDecomp n).sub_carrier_of_mem_cellNbhd hx hz hzD)

/-- **`prop:F-continuous`**, on the whole *closed* domain. Only the uniform half of
`prop:shrinking-stars` enters, so nothing here restricts `x` to the open region. -/
theorem continuousOn_F (L : LimitTower γ) : ContinuousOn L.F L.dom := by
  rw [Metric.continuousOn_iff]
  intro x hx η hη
  obtain ⟨n, hn⟩ := exists_lt_of_tendsto_zero L.tendsto_eps hη
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.1 ((L.src n).isOpen_cellNbhd x) x ((L.src n).mem_cellNbhd_self x)
  refine ⟨δ, hδ, fun a ha hadist => ?_⟩
  rw [dist_comm]
  exact lt_of_le_of_lt (dist_F_le_of_mem_tgtStar hx
    (tgtStar_subset_of_mem_cellNbhd hx ha (hball (Metric.mem_ball.2 hadist))
      (L.F_mem_tgtStar ha n))) hn

/-! #### The image lies in the interior -/

/-- **`lem:outer-incidence`, matched form**: a stage-`n` source star meets `C` exactly when the
target star of the *same abstract cell* meets `S`. Both sides reduce to the middle condition of
the blueprint's statement, which mentions only the abstract structure and its outer cycle. -/
theorem star_meets_bdry_iff (L : LimitTower γ) (n : ℕ) (σ : γ) :
    ((L.src n).star σ ∩ L.bdry).Nonempty ↔ ((L.tgt n).star σ ∩ L.bdry').Nonempty := by
  rw [← L.srcOuterSet n, ← L.tgtOuterSet n, (L.srcDecomp n).star_meets_outer_iff (L.comb n) σ,
    (L.tgtDecomp n).star_meets_outer_iff (L.comb n) σ]

/-- At a point of the open region the source star is eventually contained in the region: the
point lies in its own star, and the star diameters tend to zero. -/
theorem exists_srcStar_subset_region (hx : x ∈ L.region) : ∃ n, L.srcStar n x ⊆ L.region := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 L.isOpen_region x hx
  obtain ⟨n, hn⟩ := exists_lt_of_tendsto_zero (L.tendsto_diam_srcStar hx) hr
  refine ⟨n, fun w hw => hball (Metric.mem_ball.2 (lt_of_le_of_lt ?_ hn))⟩
  exact dist_le_diam_of_mem (isBounded_srcStar n x) hw
    (mem_srcStar_self (region_subset_dom hx) n)

/-- **`prop:image-interior`**: `F(D) ⊆ Q°`. -/
theorem F_mem_region' (hx : x ∈ L.region) : L.F x ∈ L.region' := by
  obtain ⟨n, hn⟩ := exists_srcStar_subset_region hx
  refine ⟨F_mem_dom' (region_subset_dom hx), fun hcon => ?_⟩
  obtain ⟨w, hw, hwb⟩ := (L.star_meets_bdry_iff n ((L.src n).carrier x)).2
    ⟨L.F x, L.F_mem_tgtStar (region_subset_dom hx) n, hcon⟩
  exact (hn hw).2 hwb

/-! #### Injectivity -/

/-- **`prop:F-injective`**. This is where the pointwise half of `prop:shrinking-stars` is needed,
and it is why injectivity is asserted on the open region rather than on the closed domain. -/
theorem injOn_F (L : LimitTower γ) : Set.InjOn L.F L.region := by
  intro x hx y hy hxy
  -- the target stars meet at every stage, so `lem:star-intersection` makes the source stars meet
  have hmeet : ∀ n, (L.srcStar n x ∩ L.srcStar n y).Nonempty := fun n =>
    (Realization.star_inter_nonempty_congr (L.tgtDecomp n) (L.srcDecomp n) (L.comb n)).1
      ⟨L.F x, L.F_mem_tgtStar (region_subset_dom hx) n,
        hxy ▸ L.F_mem_tgtStar (region_subset_dom hy) n⟩
  have hbound : ∀ n, dist x y ≤ diam (L.srcStar n x) + diam (L.srcStar n y) := by
    intro n
    obtain ⟨w, hwx, hwy⟩ := hmeet n
    refine le_trans (dist_triangle x w y) (add_le_add ?_ ?_)
    · exact dist_le_diam_of_mem (isBounded_srcStar n x)
        (mem_srcStar_self (region_subset_dom hx) n) hwx
    · exact dist_le_diam_of_mem (isBounded_srcStar n y) hwy
        (mem_srcStar_self (region_subset_dom hy) n)
  have hzero : dist x y ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using (tendsto_diam_srcStar_point hx).add (tendsto_diam_srcStar_point hy)) hbound
  exact dist_le_zero.1 hzero

/-! #### Density of the target skeleton -/

/-- An open cell that is not an outer cell lies in the open region: open cells are disjoint and
`S` is the union of the open outer ones. -/
theorem tgt_cell_subset_region' (n : ℕ) {σ : γ} (hσ : σ ∈ (L.str n).cells)
    (hout : σ ∉ (L.str n).outerCells) : (L.tgt n).cell σ ⊆ L.region' := by
  intro w hw
  refine ⟨(L.tgtDecomp n).cell_subset_domain hσ hw, fun hb => ?_⟩
  rw [← L.tgtOuterSet n] at hb
  exact Set.disjoint_left.1 ((L.tgtDecomp n).cell_disjoint_outerSet hσ hout) hw hb

/-- **`prop:target-skeleton-dense`**: every point of `Q°` is approximated by target skeleton
points of `Q°`. If `y` is not already on the stage-`n` skeleton its carrier is a 2-cell, and
assertion (iii) of `lem:cellulation-invariants` puts a nonboundary edge on its boundary; that
edge's open cell lies in the star of the carrier, of diameter at most `eps n`. -/
theorem exists_mem_tgt_skeletonSet (hy : y ∈ L.region') {δ : ℝ} (hδ : 0 < δ) :
    ∃ n w, w ∈ (L.tgt n).skeletonSet ∧ w ∈ L.region' ∧ dist y w < δ := by
  obtain ⟨n, hn⟩ := exists_lt_of_tendsto_zero L.tendsto_eps hδ
  by_cases hys : y ∈ (L.tgt n).skeletonSet
  · exact ⟨n, y, hys, hy, by simpa using hδ⟩
  have hyD : y ∈ L.dom' := region'_subset_dom' hy
  have hcar : (L.tgt n).carrier y ∈ (L.str n).cells := (L.tgtDecomp n).mem_cells_carrier hyD
  -- the carrier of `y` is a 2-cell: otherwise its open cell would sit on the skeleton
  have hface : (L.tgt n).carrier y ∈ (L.str n).faces := by
    refine mem_faces_of_notMem_skel hcar fun hmem => hys ?_
    exact Realization.cell_subset_skeletonSet hmem ((L.tgtDecomp n).mem_cell_carrier hyD)
  obtain ⟨f, hf, hfout, hfsub⟩ := (L.comb n).nonboundary_edge hface
  have hfc : f ∈ (L.str n).cells := (L.str n).mem_cells_of_mem_edgeSet hf
  obtain ⟨w, hw⟩ := (L.tgtDecomp n).nonempty hfc
  have hwstar : w ∈ (L.tgt n).star ((L.tgt n).carrier y) :=
    Realization.closure_cell_subset_star ((L.tgtDecomp n).sub_refl hcar)
      ((L.tgtDecomp n).subset_closure hfc hcar hfsub hw)
  refine ⟨n, w, Realization.cell_subset_skeletonSet (Or.inr hf) hw,
    tgt_cell_subset_region' n hfc (notMem_outerCells_of_nonboundary_edge hf hfout) hw,
    lt_of_le_of_lt (le_trans (dist_le_diam_of_mem (isBounded_tgt_star n _)
      ((L.tgtDecomp n).mem_star_carrier hyD) hwstar) (L.diam_tgtStar_le n hcar)) hn⟩

/-! #### Surjectivity

The blueprint reaches `y` through the density of the target skeleton and a compactness argument
in `C ∪ D`. The route taken here is shorter and needs neither: the *source* stars of the
*target* carriers of `y` are themselves a nested sequence of nonempty compacts, and every point
of their intersection is already a preimage of `y`. -/

/-- `St_{Γ_n}(car_{Γ'_n}(y))`: the source star of the target carrier of `y`. This is the set the
blueprint calls `K`, read at every stage instead of at one. -/
noncomputable def preStar (L : LimitTower γ) (n : ℕ) (y : Plane) : Set Plane :=
  (L.src n).star ((L.tgt n).carrier y)

theorem preStar_succ_subset (hy : y ∈ L.dom') (n : ℕ) :
    L.preStar (n + 1) y ⊆ L.preStar n y :=
  (L.tgtRefines n).target_star_subset (L.srcRefines n) (L.comb (n + 1)) (L.tgtDecomp n)
    (L.tgtDecomp (n + 1)) hy

theorem preStar_nonempty (hy : y ∈ L.dom') (n : ℕ) : (L.preStar n y).Nonempty :=
  (L.srcDecomp n).star_nonempty ((L.tgtDecomp n).mem_cells_carrier hy)

theorem isCompact_preStar (n : ℕ) (y : Plane) : IsCompact (L.preStar n y) :=
  (L.srcDecomp n).isCompact_star (L.comb n) L.isBounded_dom

theorem nonempty_iInter_preStar (hy : y ∈ L.dom') : (⋂ n, L.preStar n y).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
    (fun n => preStar_succ_subset hy n) (preStar_nonempty hy) (isCompact_preStar 0 y)
    fun n => (isCompact_preStar n y).isClosed

/-- **The heart of surjectivity**: a point lying in every `preStar n y` is carried to `y`. At
each stage the source carrier of `x` and the target carrier of `y` share a supercell `τ`, so the
two target stars meet, and both have diameter at most `eps n`. -/
theorem F_eq_of_mem_iInter_preStar (hy : y ∈ L.dom') (hxD : x ∈ L.dom)
    (hx : ∀ n, x ∈ L.preStar n y) : L.F x = y := by
  have hbound : ∀ n, dist (L.F x) y ≤ 2 * L.eps n := by
    intro n
    obtain ⟨τ, hτ, hxτ⟩ := Realization.mem_star_iff.1 (hx n)
    have hτc : τ ∈ (L.str n).cells := (L.comb n).sub_mem_right hτ
    -- `τ` is a supercell of the source carrier of `x` as well
    have hsub : (L.str n).sub ((L.src n).carrier x) τ :=
      (L.srcDecomp n).sub_of_mem ((L.srcDecomp n).mem_cells_carrier hxD) hτc
        ((L.srcDecomp n).mem_cell_carrier hxD) hxτ
    obtain ⟨w, hw⟩ := (L.tgtDecomp n).nonempty hτc
    have hwx : w ∈ L.tgtStar n x :=
      Realization.closure_cell_subset_star hsub (_root_.subset_closure hw)
    have hwy : w ∈ (L.tgt n).star ((L.tgt n).carrier y) :=
      Realization.closure_cell_subset_star hτ (_root_.subset_closure hw)
    have h₁ : dist (L.F x) w ≤ L.eps n := dist_F_le_of_mem_tgtStar hxD hwx
    have h₂ : dist w y ≤ L.eps n :=
      le_trans (dist_le_diam_of_mem (isBounded_tgt_star n _) hwy
        ((L.tgtDecomp n).mem_star_carrier hy))
        (L.diam_tgtStar_le n ((L.tgtDecomp n).mem_cells_carrier hy))
    calc dist (L.F x) y ≤ dist (L.F x) w + dist w y := dist_triangle _ _ _
      _ ≤ 2 * L.eps n := by linarith
  have hzero : dist (L.F x) y ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using L.tendsto_eps.const_mul 2) hbound
  exact dist_le_zero.1 hzero

/-- At a point of `Q°` the target star is eventually inside `Q°`. Here the *uniform* half of
`prop:shrinking-stars` is what is available, and it suffices. -/
theorem exists_tgt_star_subset_region' (hy : y ∈ L.region') :
    ∃ n, (L.tgt n).star ((L.tgt n).carrier y) ⊆ L.region' := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 L.isOpen_region' y hy
  obtain ⟨n, hn⟩ := exists_lt_of_tendsto_zero L.tendsto_eps hr
  refine ⟨n, fun w hw => hball (Metric.mem_ball.2 ?_)⟩
  have h₁ : dist w y ≤ diam ((L.tgt n).star ((L.tgt n).carrier y)) :=
    dist_le_diam_of_mem (isBounded_tgt_star n _) hw
      ((L.tgtDecomp n).mem_star_carrier (region'_subset_dom' hy))
  have h₂ := L.diam_tgtStar_le n ((L.tgtDecomp n).mem_cells_carrier (region'_subset_dom' hy))
  linarith

/-- **`prop:F-surjective`**: every point of `Q°` is `F` of a point of `D`. -/
theorem exists_mem_region_F_eq (hy : y ∈ L.region') : ∃ x, x ∈ L.region ∧ L.F x = y := by
  obtain ⟨n, hn⟩ := exists_tgt_star_subset_region' hy
  obtain ⟨x, hx⟩ := nonempty_iInter_preStar (region'_subset_dom' hy)
  have hmem : ∀ m, x ∈ L.preStar m y := Set.mem_iInter.1 hx
  have hxD : x ∈ L.dom := srcStar_subset_dom 0 _ (hmem 0)
  refine ⟨x, ⟨hxD, fun hb => ?_⟩, F_eq_of_mem_iInter_preStar (region'_subset_dom' hy) hxD hmem⟩
  -- the stage-`n` source star of the target carrier of `y` misses `C`, by `lem:outer-incidence`
  obtain ⟨w, hw, hwb⟩ := (L.star_meets_bdry_iff n ((L.tgt n).carrier y)).1 ⟨x, hmem n, hb⟩
  exact (hn hw).2 hwb

/-! #### Exact cell correspondence -/

/-- The source counterpart of `tgt_cell_subset_region'`. -/
theorem src_cell_subset_region (n : ℕ) {σ : γ} (hσ : σ ∈ (L.str n).cells)
    (hout : σ ∉ (L.str n).outerCells) : (L.src n).cell σ ⊆ L.region := by
  intro w hw
  refine ⟨(L.srcDecomp n).cell_subset_domain hσ hw, fun hb => ?_⟩
  rw [← L.srcOuterSet n] at hb
  exact Set.disjoint_left.1 ((L.srcDecomp n).cell_disjoint_outerSet hσ hout) hw hb

/-- A point of the open region has a nonboundary carrier: an outer cell's open cell lies on the
outer cycle. -/
theorem src_carrier_notMem_outerCells (hx : x ∈ L.region) (n : ℕ) :
    (L.src n).carrier x ∉ (L.str n).outerCells := fun hc =>
  hx.2 (by
    rw [← L.srcOuterSet n]
    exact Realization.cell_subset_outerSet hc ((L.srcDecomp n).mem_cell_carrier hx.1))

theorem tgt_carrier_notMem_outerCells (hy : y ∈ L.region') (n : ℕ) :
    (L.tgt n).carrier y ∉ (L.str n).outerCells := fun hc =>
  hy.2 (by
    rw [← L.tgtOuterSet n]
    exact Realization.cell_subset_outerSet hc ((L.tgtDecomp n).mem_cell_carrier hy.1))

/-- The half of `lem:exact-cell-correspondence` that carries the argument: an open source 2-cell
is mapped **into** the corresponding open target 2-cell.

The closed star of a 2-cell is its own closed cell, so `F x` lies in `closure σ'`; if it lay on
the frontier it would be a stage-`n` target skeleton point, and its skeleton preimage `w` would
be a second point of `D` with `F w = F x`, contradicting injectivity — while `x` itself, lying in
an open 2-cell, is not a skeleton point. -/
theorem F_mem_cell_of_mem_cell_face (n : ℕ) {σ : γ} (hσ : σ ∈ (L.str n).faces)
    (hx : x ∈ (L.src n).cell σ) : L.F x ∈ (L.tgt n).cell σ := by
  have hσc : σ ∈ (L.str n).cells := (L.str n).mem_cells_of_mem_faces hσ
  have hxr : x ∈ L.region :=
    src_cell_subset_region n hσc (notMem_outerCells_of_mem_faces hσ) hx
  have hcar : (L.src n).carrier x = σ := (L.srcDecomp n).carrier_eq hσc hx
  -- `T_n(x)` is exactly the closed target 2-cell
  have hclos : L.F x ∈ closure ((L.tgt n).cell σ) := by
    have := L.F_mem_tgtStar hxr.1 n
    rwa [tgtStar_eq, hcar, (L.tgtDecomp n).star_face_eq_closure (L.comb n) hσ] at this
  rw [(L.tgtDecomp n).closure_eq hσc] at hclos
  obtain ⟨ρ, ⟨hρ, hρsub⟩, hFρ⟩ := Set.mem_iUnion₂.1 hclos
  by_cases hρσ : ρ = σ
  · exact hρσ ▸ hFρ
  -- otherwise `F x` is a stage-`n` target skeleton point; its preimage contradicts injectivity
  exfalso
  have hFskel : L.F x ∈ (L.tgt n).skeletonSet :=
    Realization.cell_subset_skeletonSet (mem_skel_of_sub_face (L.comb n) hρ hρsub hρσ) hFρ
  obtain ⟨w, hwskel, hwF⟩ : ∃ w ∈ (L.src n).skeletonSet, (L.skelHomeo n).toFun w = L.F x := by
    rw [← (L.skelHomeo n).image_skeletonSet] at hFskel
    exact hFskel
  have hFr : L.F x ∈ L.region' := F_mem_region' hxr
  have hwr : w ∈ L.region := by
    refine ⟨(L.srcDecomp n).skeletonSet_subset_domain hwskel, fun hb => hFr.2 ?_⟩
    rw [← L.tgtOuterSet n, ← hwF, ← (L.skelHomeo n).image_outerSet]
    exact Set.mem_image_of_mem _ (by rwa [L.srcOuterSet n])
  have hwx : w = x := L.injOn_F hwr hxr (by
    rw [F_eq_skelHomeo hwskel hwr.1, hwF])
  exact Set.disjoint_left.1 ((L.srcDecomp n).cell_disjoint_skeletonSet hσ) hx (hwx ▸ hwskel)

/-- **`lem:exact-cell-correspondence`**: `F` carries each nonboundary open cell of the stage-`n`
source decomposition **onto** the corresponding open cell of the target decomposition. For a 0- or
1-cell this is `prop:skeleton-agreement` together with the skeleton homeomorphism; for a 2-cell it
is the previous lemma plus surjectivity. -/
theorem image_cell (n : ℕ) {σ : γ} (hσ : σ ∈ (L.str n).cells)
    (hout : σ ∉ (L.str n).outerCells) : L.F '' ((L.src n).cell σ) = (L.tgt n).cell σ := by
  by_cases hskel : σ ∈ V((L.str n).skel) ∪ E((L.str n).skel)
  · -- on the skeleton `F` *is* `g_n`
    rw [Set.image_congr (fun w hw => F_eq_skelHomeo
      (Realization.cell_subset_skeletonSet hskel hw)
      ((L.srcDecomp n).cell_subset_domain hσ hw))]
    exact (L.skelHomeo n).image_cell hskel
  have hface : σ ∈ (L.str n).faces := mem_faces_of_notMem_skel hσ hskel
  refine Set.Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact F_mem_cell_of_mem_cell_face n hface hw
  -- surjectivity produces a preimage; its carrier is a 2-cell, and open 2-cells are disjoint
  obtain ⟨w, hwr, rfl⟩ := exists_mem_region_F_eq (tgt_cell_subset_region' n hσ hout hy)
  refine Set.mem_image_of_mem _ ?_
  set ρ := (L.src n).carrier w with hρdef
  have hρc : ρ ∈ (L.str n).cells := (L.srcDecomp n).mem_cells_carrier hwr.1
  have hρface : ρ ∈ (L.str n).faces := by
    refine mem_faces_of_notMem_skel hρc fun hmem => ?_
    -- a skeleton carrier would put `F w` on the target skeleton, which misses the open 2-cell
    refine Set.disjoint_left.1 ((L.tgtDecomp n).cell_disjoint_skeletonSet hface) hy ?_
    rw [F_eq_skelHomeo (Realization.cell_subset_skeletonSet hmem
      ((L.srcDecomp n).mem_cell_carrier hwr.1)) hwr.1]
    refine Realization.cell_subset_skeletonSet hmem ?_
    rw [← (L.skelHomeo n).image_cell hmem]
    exact Set.mem_image_of_mem _ ((L.srcDecomp n).mem_cell_carrier hwr.1)
  have hin : L.F w ∈ (L.tgt n).cell ρ :=
    F_mem_cell_of_mem_cell_face n hρface ((L.srcDecomp n).mem_cell_carrier hwr.1)
  have : ρ = σ := by
    by_contra hne
    exact Set.disjoint_left.1 ((L.tgtDecomp n).disjoint hρc hσ hne) hin hy
  rw [← this]
  exact (L.srcDecomp n).mem_cell_carrier hwr.1

/-- **The corollary the inverse argument runs on**: `F` matches carriers. -/
theorem tgt_carrier_F (hx : x ∈ L.region) (n : ℕ) :
    (L.tgt n).carrier (L.F x) = (L.src n).carrier x := by
  refine (L.tgtDecomp n).carrier_eq ((L.srcDecomp n).mem_cells_carrier hx.1) ?_
  rw [← image_cell n ((L.srcDecomp n).mem_cells_carrier hx.1)
    (src_carrier_notMem_outerCells hx n)]
  exact Set.mem_image_of_mem _ ((L.srcDecomp n).mem_cell_carrier hx.1)

/-! #### The inverse, and the interior homeomorphism -/

open scoped Classical in
/-- **The inverse of `F`**, as an explicit function `Plane → Plane` rather than a bundled
`Homeomorph`: a chosen preimage in `D`. Surjectivity makes the choice possible and injectivity
makes it irrelevant. `Endgame.lean` consumes the pair `(F, inv)` in the `IsHomeoOn` shape, which
needs the inverse named. -/
noncomputable def inv (L : LimitTower γ) (y : Plane) : Plane :=
  if h : ∃ x, x ∈ L.region ∧ L.F x = y then h.choose else 0

theorem inv_spec (h : ∃ x, x ∈ L.region ∧ L.F x = y) :
    L.inv y ∈ L.region ∧ L.F (L.inv y) = y := by
  rw [inv, dite_eq_left h]
  exact h.choose_spec

theorem inv_mem_region (hy : y ∈ L.region') : L.inv y ∈ L.region :=
  (inv_spec (exists_mem_region_F_eq hy)).1

theorem F_inv (hy : y ∈ L.region') : L.F (L.inv y) = y :=
  (inv_spec (exists_mem_region_F_eq hy)).2

theorem inv_F (hx : x ∈ L.region) : L.inv (L.F x) = x :=
  L.injOn_F (inv_spec ⟨x, hx, rfl⟩).1 hx (inv_spec ⟨x, hx, rfl⟩).2

/-- `tgt_carrier_F` read at `inv y`. -/
theorem src_carrier_inv (hy : y ∈ L.region') (n : ℕ) :
    (L.src n).carrier (L.inv y) = (L.tgt n).carrier y := by
  have h := tgt_carrier_F (inv_mem_region hy) n
  rw [F_inv hy] at h
  exact h.symm

/-- **`prop:inverse-continuous`**: `F⁻¹ : Q° → D` is continuous. `lem:cell-neighborhood` is
applied on the *target* side; `lem:exact-cell-correspondence`, in the form `src_carrier_inv`,
transports the resulting subcell relation to the source, where the source star of `x` is small. -/
theorem continuousOn_inv (L : LimitTower γ) : ContinuousOn L.inv L.region' := by
  rw [Metric.continuousOn_iff]
  intro y hy η hη
  have hxr : L.inv y ∈ L.region := inv_mem_region hy
  obtain ⟨n, hn⟩ := exists_lt_of_tendsto_zero (tendsto_diam_srcStar_point hxr) hη
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.1 ((L.tgt n).isOpen_cellNbhd y) y ((L.tgt n).mem_cellNbhd_self y)
  refine ⟨δ, hδ, fun z hz hzdist => ?_⟩
  have hsub : (L.str n).sub ((L.tgt n).carrier y) ((L.tgt n).carrier z) :=
    (L.tgtDecomp n).sub_carrier_of_mem_cellNbhd (region'_subset_dom' hy)
      (hball (Metric.mem_ball.2 hzdist)) (region'_subset_dom' hz)
  rw [← src_carrier_inv hy n, ← src_carrier_inv hz n] at hsub
  have hmem : L.inv z ∈ L.srcStar n (L.inv y) :=
    (L.srcDecomp n).star_anti_of_sub (L.comb n) ((L.srcDecomp n).mem_cells_carrier hxr.1)
      ((L.srcDecomp n).mem_cells_carrier (inv_mem_region hz).1) hsub
      ((L.srcDecomp n).mem_star_carrier (inv_mem_region hz).1)
  exact lt_of_le_of_lt
    (dist_le_diam_of_mem (isBounded_srcStar n _) hmem (mem_srcStar_self hxr.1 n)) hn

/-- **`prop:interior-homeomorphism`**: `F : Int(C) → Q°` is a homeomorphism, in the
`Schoenflies.IsHomeoOn` shape — the map, its explicit inverse, and the four laws on the two
sets — that `Endgame.lean` and the boundary-continuity module consume. -/
theorem isHomeoOn_F (L : LimitTower γ) : IsHomeoOn L.F L.inv L.region L.region' where
  mapsTo := fun _ hx => F_mem_region' hx
  mapsTo_inv := fun _ hy => inv_mem_region hy
  continuousOn := L.continuousOn_F.mono region_subset_dom
  continuousOn_inv := L.continuousOn_inv
  invOn := ⟨fun _ hx => inv_F hx, fun _ hy => F_inv hy⟩

theorem image_region (L : LimitTower γ) : L.F '' L.region = L.region' :=
  L.isHomeoOn_F.image_eq

/-- **`prop:interior-homeomorphism`** as the blueprint states it: a homeomorphism of `Int(C)` onto
`Q°` that agrees with the stage-`N` skeleton map on `G_N ∩ (C ∪ D)` for every `N`. -/
theorem interior_homeomorphism (L : LimitTower γ) :
    IsHomeoOn L.F L.inv L.region L.region' ∧
      ∀ n, ∀ x ∈ (L.src n).skeletonSet, x ∈ L.dom → L.F x = (L.skelHomeo n).toFun x :=
  ⟨L.isHomeoOn_F, fun _ _ hx hxD => F_eq_skelHomeo hx hxD⟩

end LimitTower

end CellStructure

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/LimitMap.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/StageTower.lean ======
section


/-!
# From a sequence of transferred stages to a `LimitTower`

Two interfaces in this library were designed from opposite ends and have never met.

* `Schoenflies.GeneratedPair` (`FiniteTransfer.lean`) is what `thm:finite-transfer` consumes and
  produces: one abstract cell structure, its two realizations, the skeleton homeomorphism, the
  two cell decompositions, and weak admissibility on both sides.
* `Schoenflies.CellStructure.LimitTower` (`LimitMap.lean`) is what the limit section consumes:
  the same data indexed by `ℕ`, plus the nesting and the two halves of `prop:shrinking-stars`.

This module joins them. `Schoenflies.StageSequence` is a sequence of `GeneratedPair`s carrying
exactly the extra data the recursion of `quantitative-refinement` produces at each step — the
shared parent map, the growth of the source skeleton, the nesting of the skeleton maps, and the
two shrinking estimates — and `StageSequence.limitTower` turns one into a `LimitTower` for the
concrete source and target of the problem.

Every field is either read off a
`GeneratedPair` or is one of the four recorded facts about the concrete domains. The point of
writing it before the recursion exists is that it pins the interface down: the recursion now has
a single named target, and any mismatch between what `thm:finite-transfer` delivers and what the
limit section demands shows up here rather than at the end. Two such mismatches would otherwise
have been easy to miss, and both check out:

* `LimitTower` wants the *same* parent map on both sides (`srcRefines` and `tgtRefines` along one
  `par n`). `IsPartialTransferOf` delivers exactly that — its `refines_src` and `refines_tgt`
  share `par` — which is `lem:refinement-compatibility`(c).
* `LimitTower` wants the two cell decompositions against *closed* domains `C ∪ D` and `Q`, and
  `GeneratedPair` is parametrized by exactly those two sets.

## The four facts about the concrete domains

`LimitTower` asks for the source domain to be closed and bounded and its interior open, and the
same for the target. On the source side `IsSeparating C` gives all three:
`Schoenflies.isClosed_union_inside`, `Schoenflies.union_inside_sdiff` with
`IsSeparating.isOpen_inside`, and boundedness through `C = frontier (inside C) ⊆ closure (inside C)`
— which is why `isBounded_dom` needs no extra hypothesis, though `LimitMap.lean` warns that it is
not optional (`Metric.diam` is `0` on an unbounded set). On the target side they are the standard
facts about the square.

## Blueprint

* `Schoenflies.StageSequence` — the output of the recursion of the section *Quantitative
  refinement*: the stage-`n` matched cellulations `(Γ_n, Γ'_n)` with their parent maps and the
  two convergence statements of `prop:shrinking-stars`.
* `Schoenflies.StageSequence.limitTower` — the passage to the head of the section *The limit
  homeomorphism of the interiors*, i.e. to `tex 2568`'s "we now forget how the decompositions
  were constructed".
* `Schoenflies.StageSequence.isHomeoOn_F`, `.interior_homeomorphism` —
  **`prop:interior-homeomorphism`** for a stage sequence, which is the third conjunct of
  `Schoenflies.HasLimitHomeomorphism`.
-/

open Bornology Filter Metric Set Topology
open scoped Graph

namespace Schoenflies

variable {γ : Type*} [Nonempty γ] {S₀ : CellStructure γ} {C : Set Plane}

/-! ### The concrete domains

`LimitTower` is stated for arbitrary closed domains; the construction uses two. These are the
facts it asks about them, collected so that `limitTower` below reads as a repackaging. -/

/-- The closed Jordan domain is bounded. `IsSeparating` does not say so directly — it says the
*inside* is bounded — but `C` is the frontier of the inside, hence inside its closure. -/
theorem isBounded_union_inside (hC : IsSeparating C) : IsBounded (C ∪ inside C) := by
  rw [Set.union_comm, ← (IsRegionOf.inside C).closure_eq hC]
  exact hC.isBounded_inside.closure

/-- The interior of the closed Jordan domain is open — after the rewriting `LimitTower` needs,
which asks for `IsOpen (dom \ bdry)` rather than `IsOpen (inside C)`. -/
theorem isOpen_union_inside_sdiff (hC : IsSeparating C) : IsOpen ((C ∪ inside C) \ C) := by
  rw [union_inside_sdiff]; exact hC.isOpen_inside

/-- The interior of the closed square is open, in the same shape. -/
theorem isOpen_closedSquare_sdiff_modelCurve :
    IsOpen (Plane.closedSquare 0 1 \ modelCurve) := by
  rw [closedSquare_sdiff_modelCurve]; exact Plane.isOpen_openSquare 0 1

/-! ### A sequence of transferred stages -/

/-- **The output of the recursion of *Quantitative refinement*.**

A sequence of generated matched cellulations of the closed Jordan domain and the closed square,
each refining its predecessor along one parent map shared by the two sides, with growing source
skeletons, nested skeleton maps, and the two convergence statements of `prop:shrinking-stars`.

Every field beyond `stage` and `base` is something the recursion establishes at the step that
produces it; none is a property of a single stage, which is why they cannot live in
`GeneratedPair`. -/
structure StageSequence (γ : Type*) [Nonempty γ] (S₀ : CellStructure γ) (C : Set Plane) where
  /-- The stage-`n` matched cellulation `(Γ_n, Γ'_n)`, with both realizations. -/
  stage : ℕ → GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1)
  /-- The parent map from stage `n + 1` to stage `n`, shared by the two sides. -/
  par : ℕ → γ → γ
  /-- Both compatible refinements, source-skeleton growth, and nesting of the skeleton maps. -/
  transition : ∀ n, StageTransition (stage (n + 1)) (stage n) (par n)
  /-- The uniform target mesh, `2 ε_n` of the blueprint. -/
  eps : ℕ → ℝ
  /-- **`prop:shrinking-stars`, the uniform half.** -/
  diam_tgtStar_le : ∀ n, ∀ ⦃σ⦄, σ ∈ (stage n).str.cells → diam ((stage n).tgt.star σ) ≤ eps n
  /-- …and the mesh tends to zero. -/
  tendsto_eps : Tendsto eps atTop (nhds 0)
  /-- **`prop:shrinking-stars`, the pointwise half.** -/
  tendsto_diam_srcStar : ∀ ⦃x⦄, x ∈ inside C →
    Tendsto (fun n => diam ((stage n).src.star ((stage n).src.carrier x))) atTop (nhds 0)
  /-- The combinatorial invariants hold at the base of `def:generated-structure`; every stage
  inherits them by `GeneratedPair.combInvariants`. -/
  base : S₀.CombInvariants
  /-- `C` separates the plane — `thm:jordan`, which the caller has. -/
  isSeparating : IsSeparating C

namespace StageSequence

variable (T : StageSequence γ S₀ C)

/-- Consecutive source realizations refine along the recorded parent map. -/
theorem refines_src (n : ℕ) :
    (T.stage (n + 1)).src.Refines (T.stage n).src (T.par n) :=
  (T.transition n).refines_src

/-- The target realizations refine along the same parent map. -/
theorem refines_tgt (n : ℕ) :
    (T.stage (n + 1)).tgt.Refines (T.stage n).tgt (T.par n) :=
  (T.transition n).refines_tgt

/-- The realized source skeletons grow from one stage to the next. -/
theorem skeletonSet_mono (n : ℕ) :
    (T.stage n).src.skeletonSet ⊆ (T.stage (n + 1)).src.skeletonSet :=
  (T.transition n).sourceSkeletonSet_subset

/-- Consecutive skeleton homeomorphisms agree on the preceding source skeleton. -/
theorem skelHomeo_succ (n : ℕ) :
    Set.EqOn (T.stage (n + 1)).homeo.toFun (T.stage n).homeo.toFun
      (T.stage n).src.skeletonSet :=
  (T.transition n).homeo_eqOn

/-- **The tower the limit section consumes.** Every field is read off the stages or is one of
the four facts about the two concrete domains; there is no mathematics here beyond the two
recorded above. -/
def limitTower : CellStructure.LimitTower γ where
  str n := (T.stage n).str
  src n := (T.stage n).src
  tgt n := (T.stage n).tgt
  skelHomeo n := (T.stage n).homeo
  par := T.par
  dom := C ∪ inside C
  bdry := C
  dom' := Plane.closedSquare 0 1
  bdry' := modelCurve
  eps := T.eps
  srcDecomp n := (T.stage n).src_isCellDecomposition
  tgtDecomp n := (T.stage n).tgt_isCellDecomposition
  comb n := (T.stage n).combInvariants T.base
  srcRefines := T.refines_src
  tgtRefines := T.refines_tgt
  srcOuterSet n := (T.stage n).src_isWeaklyAdmissible.outerSet_eq
  tgtOuterSet n := (T.stage n).tgt_isWeaklyAdmissible.outerSet_eq
  isClosed_dom := isClosed_union_inside T.isSeparating
  isClosed_dom' := Plane.isClosed_closedSquare 0 1
  isBounded_dom := isBounded_union_inside T.isSeparating
  isBounded_dom' := Plane.isBounded_closedSquare 0 1
  isOpen_int := isOpen_union_inside_sdiff T.isSeparating
  isOpen_int' := isOpen_closedSquare_sdiff_modelCurve
  skeletonSet_mono := T.skeletonSet_mono
  skelHomeo_succ := T.skelHomeo_succ
  diam_tgtStar_le := T.diam_tgtStar_le
  tendsto_eps := T.tendsto_eps
  tendsto_diam_srcStar := by
    intro x hx
    exact T.tendsto_diam_srcStar (by rwa [union_inside_sdiff] at hx)

@[simp] theorem limitTower_region : T.limitTower.region = inside C := union_inside_sdiff C

@[simp] theorem limitTower_region' : T.limitTower.region' = Plane.openSquare 0 1 :=
  closedSquare_sdiff_modelCurve

/-- **`prop:interior-homeomorphism` for a stage sequence**, in the `Schoenflies.IsHomeoOn` shape
`Schoenflies.HasLimitHomeomorphism` asks for: the limit map is a homeomorphism of the open
Jordan domain onto the open square. -/
theorem isHomeoOn_F :
    IsHomeoOn T.limitTower.F T.limitTower.inv (inside C) (Plane.openSquare 0 1) := by
  have h := T.limitTower.isHomeoOn_F
  rwa [limitTower_region, limitTower_region'] at h

/-- **`prop:skeleton-agreement`** for a stage sequence: on the closed domain the limit map agrees
with every stage's skeleton homeomorphism wherever that stage's skeleton reaches.

This is the bridge that will discharge `Schoenflies.HasAnchorCrosscuts`: the crosscut a stage
produces between two anchors lies in that stage's skeleton, so `F` carries it to the target
crosscut by the *finite* map, and `Schoenflies.image_sdiff_eq_of_eqOn` finishes. -/
theorem F_eq_skelHomeo {n : ℕ} {x : Plane} (hx : x ∈ (T.stage n).src.skeletonSet)
    (hxD : x ∈ C ∪ inside C) : T.limitTower.F x = (T.stage n).homeo.toFun x :=
  CellStructure.LimitTower.F_eq_skelHomeo hx hxD

end StageSequence

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/StageTower.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/SourceJoining.lean ======
section


/-!
# Polygonal joining ears for boundary-touching source crosscuts

When both ends of the auxiliary face crosscut lie on the wild outer curve, deleting that curve
separates the crosscut/grid carrier from the old nonboundary source carrier.  The last step of
`prop:local-grid-attachment` joins those two carriers by a simple polygonal arc in the open
source domain.

This module begins with the finite inner construction: re-overlay the already-subdivided source
core, crosscut, and grid together with the joining segments, retaining every old inner vertex.
`OverlayExtension` then supplies the plane-subdivision certificate automatically.
-/

open Set
open scoped Graph

namespace Schoenflies

open _root_.Schoenflies.Graph

variable {γ : Type*} {S₀ : CellStructure γ}
  {srcOuter srcDom tgtOuter tgtDom : Set Plane}
  {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}

namespace Graph

variable {β : Type*} {G A B : _root_.Graph Plane β} {drawing : β → ℝ → Plane}

/-- Two edge-disjoint subgraphs of one plane drawing can meet only at vertices common to both.
This is the converse interface used when an already-plane union is re-subdivided on one side. -/
theorem IsDrawing.common_vertices_of_disjoint_subgraphs (h : G.IsDrawing drawing)
    (hA : A ≤ G) (hB : B ≤ G) (hdisj : Disjoint E(A) E(B))
    {x : Plane} (hxA : x ∈ _root_.Graph.pointSet A drawing)
    (hxB : x ∈ _root_.Graph.pointSet B drawing) :
    x ∈ V(A) ∩ V(B) := by
  rcases hxA with hxAV | hxAE
  · refine ⟨hxAV, ?_⟩
    rcases hxB with hxBV | hxBE
    · exact hxBV
    · obtain ⟨e, heB, hxe⟩ := Set.mem_iUnion₂.1 hxBE
      obtain ⟨u, v, huv⟩ := B.exists_isLink_of_mem_edgeSet heB
      rcases h.vertex_mem_edgeArc (hB.isLink_mono huv) (hA.vertexSet_mono hxAV) hxe with
        rfl | rfl
      · exact huv.left_mem
      · exact huv.right_mem
  · rcases hxB with hxBV | hxBE
    · refine ⟨?_, hxBV⟩
      obtain ⟨e, heA, hxe⟩ := Set.mem_iUnion₂.1 hxAE
      obtain ⟨u, v, huv⟩ := A.exists_isLink_of_mem_edgeSet heA
      rcases h.vertex_mem_edgeArc (hA.isLink_mono huv) (hB.vertexSet_mono hxBV) hxe with
        rfl | rfl
      · exact huv.left_mem
      · exact huv.right_mem
    · obtain ⟨e, heA, hxe⟩ := Set.mem_iUnion₂.1 hxAE
      obtain ⟨f, hfB, hxf⟩ := Set.mem_iUnion₂.1 hxBE
      have hef : e ≠ f := fun hef => Set.disjoint_left.1 hdisj heA (hef ▸ hfB)
      have hinter := h.edge_inter
        (hA.edgeSet_mono heA) (hB.edgeSet_mono hfB) hef hxe hxf
      obtain ⟨a, b, hab⟩ := A.exists_isLink_of_mem_edgeSet heA
      obtain ⟨c, d, hcd⟩ := B.exists_isLink_of_mem_edgeSet hfB
      have hxAV : x ∈ V(A) := by
        rcases h.vertex_mem_edgeArc (hA.isLink_mono hab) hinter.1 hxe with rfl | rfl
        · exact hab.left_mem
        · exact hab.right_mem
      have hxBV : x ∈ V(B) := by
        rcases h.vertex_mem_edgeArc (hB.isLink_mono hcd) hinter.1 hxf with rfl | rfl
        · exact hcd.left_mem
        · exact hcd.right_mem
      exact ⟨hxAV, hxBV⟩

end Graph

/-- The distinct head and last vertices of a polygonal chain are endpoints of segments retained
by `segsOf`, even when the input list contains repeated consecutive vertices. -/
theorem head_getLast_mem_endSet_segsOf {vs : List Plane} (hvs : vs ≠ [])
    (hne : vs.head hvs ≠ vs.getLast hvs) :
    vs.head hvs ∈ endSet (segsOf vs) ∧ vs.getLast hvs ∈ endSet (segsOf vs) := by
  classical
  induction vs with
  | nil => exact (hvs rfl).elim
  | cons u tl ih =>
      match tl with
      | [] => exact (hne rfl).elim
      | v :: rest =>
          rw [segsOf_cons_cons]
          by_cases huv : u = v
          · rw [ite_eq_left huv]
            subst u
            exact ih (List.cons_ne_nil v rest) hne
          · rw [ite_eq_right huv]
            constructor
            · exact ⟨(u, v), List.mem_cons_self, Or.inl rfl⟩
            · by_cases hvlast : v = (v :: rest).getLast (List.cons_ne_nil v rest)
              · exact ⟨(u, v), List.mem_cons_self, Or.inr (by
                  rw [List.getLast_cons (a := u) (List.cons_ne_nil v rest)]
                  exact hvlast.symm)⟩
              · obtain ⟨-, hlast⟩ := ih (List.cons_ne_nil v rest) hvlast
                obtain ⟨A, hA, hxA⟩ := hlast
                exact ⟨A, List.mem_cons_of_mem _ hA, by
                  rw [List.getLast_cons (a := u) (List.cons_ne_nil v rest)]
                  exact hxA⟩

namespace SourceNonboundarySegmentCover

variable {Q : SourceNonboundarySegmentCover P} {J : Piece} {p : Plane}
  {s epsilon : ℝ} {extra : List Plane}

/-- Re-overlay the complete auxiliary-crosscut inner graph together with a list of polygonal
joining segments. -/
noncomputable def joinedCrosscutOverlay
    (Q : SourceNonboundarySegmentCover P) (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) (joins : List Piece) : Graph Plane Piece :=
  extendOverlay (Q.crosscutPieces J p s epsilon)
    (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList) joins

instance joinedCrosscutOverlay_finite
    (Q : SourceNonboundarySegmentCover P) (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) (joins : List Piece) :
    (Q.joinedCrosscutOverlay J p s epsilon extra joins).Finite :=
  extendOverlay_finite _ _ _

/-- The joined inner overlay occupies exactly the old core/crosscut/grid carrier together with
the polygonal joining carrier. -/
theorem joinedCrosscutOverlay_pointSet (Q : SourceNonboundarySegmentCover P)
    (J : Piece) (p : Plane) (s epsilon : ℝ) (extra : List Plane) (joins : List Piece) :
    Graph.pointSet (Q.joinedCrosscutOverlay J p s epsilon extra joins) segmentDrawing =
      Graph.pointSet (Q.crosscutOverlay J p s epsilon extra) segmentDrawing ∪ cover joins := by
  exact extendOverlay_pointSet _ _ _

/-- The joined inner overlay is a finite straight-line plane graph. -/
theorem joinedCrosscutOverlay_isDrawing
    (hs : 0 < s) (hJ : J.Nondeg) {joins : List Piece}
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    Graph.IsDrawing (Q.joinedCrosscutOverlay J p s epsilon extra joins) segmentDrawing :=
  extendOverlay_isDrawing (Q.crosscutPieces_nondeg hs hJ) hjoins

/-- Every vertex of the core/crosscut/grid overlay survives the joining re-overlay. -/
theorem crosscutOverlayVertices_subset_joinedCrosscutOverlay
    (hs : 0 < s) (hJ : J.Nondeg) {joins : List Piece}
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    V(Q.crosscutOverlay J p s epsilon extra) ⊆
      V(Q.joinedCrosscutOverlay J p s epsilon extra joins) :=
  attachGraphVertices_subset_extendOverlay (Q.crosscutPieces_nondeg hs hJ) hjoins

/-- The joined inner overlay is a plane subdivision extension of the complete old inner
crosscut overlay. -/
theorem crosscutOverlay_isPlaneSubdivisionExtension_joined
    (hs : 0 < s) (hJ : J.Nondeg) {joins : List Piece}
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    IsPlaneSubdivisionExtension
      (Q.crosscutOverlay J p s epsilon extra) segmentDrawing
      (Q.joinedCrosscutOverlay J p s epsilon extra joins) segmentDrawing :=
  attachGraph_isPlaneSubdivisionExtension_extendOverlay
    (Q.crosscutPieces_nondeg hs hJ) hjoins

/-- Every old inner edge is absorbed by its subdivision in the joined overlay. -/
theorem joinedCrosscutOverlay_old_edge_subset
    (hs : 0 < s) (hJ : J.Nondeg) {joins : List Piece}
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    ∀ {A : Piece}, A ∈ E(Q.crosscutOverlay J p s epsilon extra) → ∀ {R : Piece},
      R ∈ E(Q.joinedCrosscutOverlay J p s epsilon extra joins) →
      (Graph.edgeArc segmentDrawing R ∩
        (Graph.edgeArc segmentDrawing A \
          V(Q.joinedCrosscutOverlay J p s epsilon extra joins))).Nonempty →
      Graph.edgeArc segmentDrawing R ⊆ Graph.edgeArc segmentDrawing A := by
  intro A hA R hR hmeet
  exact extendOverlay_edge_subset (Q.crosscutPieces_nondeg hs hJ) hjoins hA hR hmeet

/-- A joined-overlay edge meeting the joining carrier away from overlay vertices is absorbed by
that carrier. -/
theorem joinedCrosscutOverlay_join_subset
    (hs : 0 < s) (hJ : J.Nondeg) {joins : List Piece}
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    ∀ {R : Piece}, R ∈ E(Q.joinedCrosscutOverlay J p s epsilon extra joins) →
      (Graph.edgeArc segmentDrawing R ∩
        (cover joins \ V(Q.joinedCrosscutOverlay J p s epsilon extra joins))).Nonempty →
      Graph.edgeArc segmentDrawing R ⊆ cover joins := by
  intro R hR hmeet
  obtain ⟨z, hzR, hzJoin, hznot⟩ := hmeet
  obtain ⟨A, hA, hzA⟩ := mem_cover_iff.1 hzJoin
  obtain ⟨R', hR', hzR', hR'A⟩ :=
    exists_overlayPiece_mem_subset
      (points := attachPoints
        (extendedOverlayPieces (Q.crosscutPieces J p s epsilon)
          (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList) joins)
        (Q.crosscutOverlay J p s epsilon extra).vertexFinset.toList)
      (P₀ := A)
      (List.mem_append_right
        (currentOverlayPieces (Q.crosscutPieces J p s epsilon)
          (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)) hA)
      hzA
  have hzR'Arc : z ∈ Graph.edgeArc segmentDrawing R' := by
    rwa [edgeArc_segmentDrawing]
  have hRR' : R = R' :=
    (Q.joinedCrosscutOverlay_isDrawing hs hJ hjoins).unique_edge_at
      hR hR' hznot hzR hzR'Arc
  rw [hRR', edgeArc_segmentDrawing]
  exact fun x hx => mem_cover_iff.2 ⟨A, hA, hR'A hx⟩

/-- Every endpoint of a joining segment is a vertex of the joined inner overlay. -/
theorem joinEnds_subset_joinedCrosscutOverlay
    (hs : 0 < s) (hJ : J.Nondeg) {joins : List Piece}
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    endSet joins ⊆ V(Q.joinedCrosscutOverlay J p s epsilon extra joins) := by
  intro x hx
  obtain ⟨A, hA, hxA⟩ := hx
  change x ∈ V(overlayGraph
    (extendedOverlayPieces (Q.crosscutPieces J p s epsilon)
      (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList) joins)
    (attachPoints
      (extendedOverlayPieces (Q.crosscutPieces J p s epsilon)
        (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList) joins)
      (Q.crosscutOverlay J p s epsilon extra).vertexFinset.toList))
  apply overlayGraph_mem_vertexSet_of_mem_cover
  · intro R hR
    rcases List.mem_append.1 hR with hR | hR
    · exact currentOverlayPieces_nondeg (Q.crosscutPieces_nondeg hs hJ) R hR
    · exact hjoins R hR
  · exact attachPoints_endsAreCut _ _ A
      (List.mem_append_right _ hA) x hxA
  · exact mem_cover_iff.2 ⟨A, List.mem_append_right _ hA, by
      rcases hxA with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _⟩

/-! ### Fresh relabelling and the wild outer graph -/

/-- Fresh abstract edge names for the joined inner overlay. -/
structure JoinedCrosscutOverlayRelabeling
    (w : Q.CrosscutOverlayRelabeling J p s epsilon extra) (joins : List Piece) where
  name : Piece → γ
  name_inj : InjOn name E(Q.joinedCrosscutOverlay J p s epsilon extra joins)
  name_fresh : ∀ R ∈ E(Q.joinedCrosscutOverlay J p s epsilon extra joins),
    name R ∉ P.str.cells

/-- An infinite cell-name type supplies fresh names for the joined overlay. -/
theorem CrosscutOverlayRelabeling.exists_joinedRelabeling [Infinite γ]
    (w : Q.CrosscutOverlayRelabeling J p s epsilon extra) (joins : List Piece) :
    Nonempty (JoinedCrosscutOverlayRelabeling w joins) := by
  obtain ⟨name, hname, hfresh⟩ := exists_finiteGraph_edgeRelabeling_avoiding γ
    (Q.joinedCrosscutOverlay J p s epsilon extra joins) P.str.cells P.str.finite_cells
  exact ⟨⟨name, hname, hfresh⟩⟩

namespace JoinedCrosscutOverlayRelabeling

variable {joins : List Piece}
  {w : Q.CrosscutOverlayRelabeling J p s epsilon extra}
  (u : JoinedCrosscutOverlayRelabeling w joins)

/-- The unchanged mapped wild outer graph. -/
abbrev outerGraph (_u : JoinedCrosscutOverlayRelabeling w joins) :
    _root_.Graph Plane γ := P.str.outerGraph.map P.src.pos

/-- The freshly relabelled joined inner overlay. -/
noncomputable abbrev innerGraph : _root_.Graph Plane γ :=
  (Q.joinedCrosscutOverlay J p s epsilon extra joins).relabelEdges u.name u.name_inj

/-- The mixed graph after adjoining the polygonal join. -/
noncomputable def graph : _root_.Graph Plane γ := u.outerGraph.union u.innerGraph

/-- The joined drawing keeps the wild outer parametrizations and draws every inner edge as a
straight segment. -/
noncomputable def drawing : γ → ℝ → Plane := by
  classical
  exact fun e =>
    if e ∈ E(P.str.outerGraph) then P.src.drawing e
    else (Q.joinedCrosscutOverlay J p s epsilon extra joins).relabelDrawing
      u.name segmentDrawing e

theorem compatible : u.outerGraph.Compatible u.innerGraph := by
  apply _root_.Graph.Compatible.of_disjoint_edgeSet
  rw [Set.disjoint_left, _root_.Graph.edgeSet_map, _root_.Graph.edgeSet_relabelEdges]
  intro e heOuter heInner
  obtain ⟨R, hR, hname⟩ := heInner
  rw [← hname] at heOuter
  exact u.name_fresh R hR
    (P.str.mem_cells_of_mem_edgeSet (P.str.outerGraph_le.edgeSet_mono heOuter))

theorem disjoint_edgeSet : Disjoint E(u.outerGraph) E(u.innerGraph) := by
  rw [Set.disjoint_left, _root_.Graph.edgeSet_map, _root_.Graph.edgeSet_relabelEdges]
  intro e heOuter heInner
  obtain ⟨R, hR, hname⟩ := heInner
  rw [← hname] at heOuter
  exact u.name_fresh R hR
    (P.str.mem_cells_of_mem_edgeSet (P.str.outerGraph_le.edgeSet_mono heOuter))

theorem drawing_of_outer {e : γ} (he : e ∈ E(P.str.outerGraph)) :
    u.drawing e = P.src.drawing e := by simp [drawing, he]

theorem drawing_of_inner {e : γ} (he : e ∈ E(u.innerGraph)) :
    u.drawing e =
      (Q.joinedCrosscutOverlay J p s epsilon extra joins).relabelDrawing
        u.name segmentDrawing e := by
  rw [drawing, ite_eq_right]
  obtain ⟨R, hR, rfl⟩ := he
  exact fun heOuter => u.name_fresh R hR
    (P.str.mem_cells_of_mem_edgeSet (P.str.outerGraph_le.edgeSet_mono heOuter))

theorem outer_isDrawing : u.outerGraph.IsDrawing u.drawing := by
  apply Schoenflies.Graph.isDrawing_congr_of_eqOn
    (P.src.isDrawing.mono (P.str.outerGraph_le.map P.src.pos))
  intro e he
  apply u.drawing_of_outer
  rwa [_root_.Graph.edgeSet_map] at he

theorem inner_isDrawing (hs : 0 < s) (hJ : J.Nondeg)
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    u.innerGraph.IsDrawing u.drawing := by
  apply Schoenflies.Graph.isDrawing_congr_of_eqOn
    ((Q.joinedCrosscutOverlay_isDrawing hs hJ hjoins).relabelEdges u.name_inj)
  intro e he
  exact u.drawing_of_inner he

theorem outer_pointSet :
    _root_.Graph.pointSet u.outerGraph u.drawing = srcOuter := by
  calc
    _root_.Graph.pointSet u.outerGraph u.drawing =
        _root_.Graph.pointSet u.outerGraph P.src.drawing := by
      apply _root_.Graph.pointSet_congr
      intro e he
      simpa only [_root_.Graph.edgeArc] using congrArg
        (fun f : ℝ → Plane => f '' unitInterval)
        (u.drawing_of_outer (by rwa [_root_.Graph.edgeSet_map] at he))
    _ = P.src.outerSet := rfl
    _ = srcOuter := P.src_isWeaklyAdmissible.outerSet_eq

theorem inner_pointSet :
    _root_.Graph.pointSet u.innerGraph u.drawing =
      _root_.Graph.pointSet (Q.joinedCrosscutOverlay J p s epsilon extra joins)
        segmentDrawing := by
  calc
    _root_.Graph.pointSet u.innerGraph u.drawing =
        _root_.Graph.pointSet u.innerGraph
          ((Q.joinedCrosscutOverlay J p s epsilon extra joins).relabelDrawing
            u.name segmentDrawing) := by
      apply _root_.Graph.pointSet_congr
      intro e he
      simpa only [_root_.Graph.edgeArc] using congrArg
        (fun f : ℝ → Plane => f '' unitInterval) (u.drawing_of_inner he)
    _ = _root_.Graph.pointSet (Q.joinedCrosscutOverlay J p s epsilon extra joins)
        segmentDrawing := _root_.Graph.pointSet_relabelEdges u.name_inj

/-- The joined inner overlay remains plane when every joining segment lies in the open source
domain. -/
theorem graph_isDrawing (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    u.graph.IsDrawing u.drawing := by
  apply Schoenflies.Graph.isDrawing_union_of_common_vertices
    u.outer_isDrawing (u.inner_isDrawing hs hJ hjoins) u.compatible
  intro x hxOuter hxInner
  rw [u.outer_pointSet] at hxOuter
  rw [u.inner_pointSet, Q.joinedCrosscutOverlay_pointSet] at hxInner
  rcases hxInner with hxOldInner | hxJoin
  · have hxOldOuter : x ∈ _root_.Graph.pointSet w.outerGraph w.drawing := by
      rwa [w.outer_pointSet]
    have hxOldInner' : x ∈ _root_.Graph.pointSet w.innerGraph w.drawing := by
      rwa [w.inner_pointSet]
    have hOldDisjoint : Disjoint E(w.outerGraph) E(w.innerGraph) := by
      rw [Set.disjoint_left, _root_.Graph.edgeSet_map,
        _root_.Graph.edgeSet_relabelEdges]
      intro e heOuter heInner
      obtain ⟨R, hR, hname⟩ := heInner
      rw [← hname] at heOuter
      exact w.name_fresh R hR
        (P.str.mem_cells_of_mem_edgeSet (P.str.outerGraph_le.edgeSet_mono heOuter))
    have hxOldVertices :=
      Schoenflies.Graph.IsDrawing.common_vertices_of_disjoint_subgraphs
        (w.graph_isDrawing hs hJ hJgeom hwindow)
        (_root_.Graph.left_le_union _ _) w.compatible.right_le_union hOldDisjoint
        hxOldOuter hxOldInner'
    refine ⟨hxOldVertices.1, ?_⟩
    rw [_root_.Graph.vertexSet_relabelEdges] at hxOldVertices ⊢
    exact Q.crosscutOverlayVertices_subset_joinedCrosscutOverlay
      hs hJ hjoins hxOldVertices.2
  · exact ((hjoinsOpen hxJoin).2 hxOuter).elim

/-- The joined mixed graph is finite. -/
theorem graph_finite : u.graph.Finite where
  finite_vertexSet := by
    rw [graph, _root_.Graph.vertexSet_union, outerGraph, _root_.Graph.vertexSet_map,
      _root_.Graph.vertexSet_relabelEdges]
    exact ((P.str.finite_vertexSet.subset P.str.outerGraph_le.vertexSet_mono).image
      P.src.pos).union
      (_root_.Graph.finite_vertexSet
        (Q.joinedCrosscutOverlay J p s epsilon extra joins))
  finite_edgeSet := by
    rw [graph, _root_.Graph.edgeSet_union, outerGraph, _root_.Graph.edgeSet_map,
      _root_.Graph.edgeSet_relabelEdges]
    exact (P.str.finite_edgeSet.subset P.str.outerGraph_le.edgeSet_mono).union
      ((_root_.Graph.finite_edgeSet
        (Q.joinedCrosscutOverlay J p s epsilon extra joins)).image u.name)

/-- Exact carrier of the joined mixed graph. -/
theorem graph_pointSet :
    _root_.Graph.pointSet u.graph u.drawing =
      _root_.Graph.pointSet w.graph w.drawing ∪ cover joins := by
  rw [graph, _root_.Graph.pointSet_union, u.outer_pointSet, u.inner_pointSet,
    Q.joinedCrosscutOverlay_pointSet]
  calc
    srcOuter ∪
        (_root_.Graph.pointSet (Q.crosscutOverlay J p s epsilon extra)
          segmentDrawing ∪ cover joins) =
        (srcOuter ∪
          _root_.Graph.pointSet (Q.crosscutOverlay J p s epsilon extra) segmentDrawing) ∪
            cover joins := by ac_rfl
    _ = _root_.Graph.pointSet w.graph w.drawing ∪ cover joins := by
      rw [CrosscutOverlayRelabeling.graph, _root_.Graph.pointSet_union,
        w.outer_pointSet, w.inner_pointSet]

/-- Every vertex of the old mixed crosscut graph survives the joining re-overlay. -/
theorem oldVertices_subset_graph (hs : 0 < s) (hJ : J.Nondeg)
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    V(w.graph) ⊆ V(u.graph) := by
  intro x hx
  rw [CrosscutOverlayRelabeling.graph, _root_.Graph.vertexSet_union] at hx
  rw [graph, _root_.Graph.vertexSet_union]
  rcases hx with hxOuter | hxInner
  · exact Or.inl hxOuter
  · exact Or.inr (by
      rw [_root_.Graph.vertexSet_relabelEdges] at hxInner ⊢
      exact Q.crosscutOverlayVertices_subset_joinedCrosscutOverlay
        hs hJ hjoins hxInner)

/-- A new mixed edge meeting an old mixed edge away from new vertices is one of that old edge's
subdivision pieces. -/
theorem old_edge_subset (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    ∀ {e : γ}, e ∈ E(w.graph) → ∀ {f : γ}, f ∈ E(u.graph) →
      (_root_.Graph.edgeArc u.drawing f ∩
        (_root_.Graph.edgeArc w.drawing e \ V(u.graph))).Nonempty →
      _root_.Graph.edgeArc u.drawing f ⊆ _root_.Graph.edgeArc w.drawing e := by
  intro e he f hf hmeet
  obtain ⟨z, hzf, hze, hznot⟩ := hmeet
  rcases he with heOuter | heInner
  · have heAbstract : e ∈ E(P.str.outerGraph) := by
      rwa [_root_.Graph.edgeSet_map] at heOuter
    have heNew : e ∈ E(u.graph) := Or.inl heOuter
    have hzeNew : z ∈ _root_.Graph.edgeArc u.drawing e := by
      have hu := u.drawing_of_outer heAbstract
      have hw := w.drawing_of_outer heAbstract
      rw [_root_.Graph.edgeArc, hu]
      rw [_root_.Graph.edgeArc, hw] at hze
      exact hze
    have hef : e = f :=
      (u.graph_isDrawing hs hJ hJgeom hwindow hjoins hjoinsOpen).unique_edge_at
        heNew hf hznot hzeNew hzf
    subst f
    have hu := u.drawing_of_outer heAbstract
    have hw := w.drawing_of_outer heAbstract
    intro y hy
    rw [_root_.Graph.edgeArc, hu] at hy
    rw [_root_.Graph.edgeArc, hw]
    exact hy
  · obtain ⟨A, hA, rfl⟩ := heInner
    have hAOld : w.name A ∈ E(w.innerGraph) := ⟨A, hA, rfl⟩
    have hOldArc : _root_.Graph.edgeArc w.drawing (w.name A) =
        _root_.Graph.edgeArc segmentDrawing A := by
      calc
        _root_.Graph.edgeArc w.drawing (w.name A) =
            _root_.Graph.edgeArc
              ((Q.crosscutOverlay J p s epsilon extra).relabelDrawing
                w.name segmentDrawing) (w.name A) := by
          simpa only [_root_.Graph.edgeArc] using congrArg
            (fun g : ℝ → Plane => g '' unitInterval) (w.drawing_of_inner hAOld)
        _ = _root_.Graph.edgeArc segmentDrawing A :=
          _root_.Graph.edgeArc_relabelDrawing w.name_inj hA
    rcases hf with hfOuter | hfInner
    · exfalso
      have hzOldOuter : z ∈ _root_.Graph.pointSet w.outerGraph w.drawing := by
        rw [w.outer_pointSet, ← u.outer_pointSet]
        exact _root_.Graph.edgeArc_subset_pointSet hfOuter hzf
      have hzOldInner : z ∈ _root_.Graph.pointSet w.innerGraph w.drawing :=
        _root_.Graph.edgeArc_subset_pointSet hAOld (hOldArc ▸ hze)
      have hOldDisjoint : Disjoint E(w.outerGraph) E(w.innerGraph) := by
        rw [Set.disjoint_left, _root_.Graph.edgeSet_map,
          _root_.Graph.edgeSet_relabelEdges]
        intro g hgOuter hgInner
        obtain ⟨R, hR, hname⟩ := hgInner
        rw [← hname] at hgOuter
        exact w.name_fresh R hR
          (P.str.mem_cells_of_mem_edgeSet
            (P.str.outerGraph_le.edgeSet_mono hgOuter))
      have hzOldVertex :=
        Schoenflies.Graph.IsDrawing.common_vertices_of_disjoint_subgraphs
          (w.graph_isDrawing hs hJ hJgeom hwindow)
          (_root_.Graph.left_le_union _ _) w.compatible.right_le_union hOldDisjoint
          hzOldOuter hzOldInner |>.2
      apply hznot
      rw [graph, _root_.Graph.vertexSet_union]
      exact Or.inr (by
        rw [_root_.Graph.vertexSet_relabelEdges] at hzOldVertex ⊢
        exact Q.crosscutOverlayVertices_subset_joinedCrosscutOverlay
          hs hJ hjoins hzOldVertex)
    · obtain ⟨R, hR, rfl⟩ := hfInner
      have hRNew : u.name R ∈ E(u.innerGraph) := ⟨R, hR, rfl⟩
      have hNewArc : _root_.Graph.edgeArc u.drawing (u.name R) =
          _root_.Graph.edgeArc segmentDrawing R := by
        calc
          _root_.Graph.edgeArc u.drawing (u.name R) =
              _root_.Graph.edgeArc
                ((Q.joinedCrosscutOverlay J p s epsilon extra joins).relabelDrawing
                  u.name segmentDrawing) (u.name R) := by
            simpa only [_root_.Graph.edgeArc] using congrArg
              (fun g : ℝ → Plane => g '' unitInterval) (u.drawing_of_inner hRNew)
          _ = _root_.Graph.edgeArc segmentDrawing R :=
            _root_.Graph.edgeArc_relabelDrawing u.name_inj hR
      rw [hNewArc, hOldArc]
      apply Q.joinedCrosscutOverlay_old_edge_subset hs hJ hjoins hA hR
      refine ⟨z, hNewArc ▸ hzf, hOldArc ▸ hze, ?_⟩
      intro hzLocal
      apply hznot
      rw [graph, _root_.Graph.vertexSet_union]
      exact Or.inr (by rwa [_root_.Graph.vertexSet_relabelEdges])

/-- The joined mixed graph is a plane subdivision extension of the complete old mixed graph. -/
theorem oldGraph_isPlaneSubdivisionExtension (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    IsPlaneSubdivisionExtension w.graph w.drawing u.graph u.drawing where
  finite := u.graph_finite
  oldIsDrawing := w.graph_isDrawing hs hJ hJgeom hwindow
  isDrawing := u.graph_isDrawing hs hJ hJgeom hwindow hjoins hjoinsOpen
  vertexSet_subset := u.oldVertices_subset_graph hs hJ hjoins
  pointSet_subset := by
    rw [u.graph_pointSet]
    exact subset_union_left
  edge_subset := by
    intro e he f hf hmeet
    exact u.old_edge_subset hs hJ hJgeom hwindow hjoins hjoinsOpen he hf hmeet

/-- The exact trace of the old mixed carrier remains 2-connected in the joined graph. -/
theorem oldTrace_isTwoConnected (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter)
    (htwo : w.graph.IsTwoConnected) :
    (_root_.Graph.traceGraph u.graph u.drawing
      (_root_.Graph.pointSet w.graph w.drawing)).IsTwoConnected :=
  (u.oldGraph_isPlaneSubdivisionExtension hs hJ hJgeom hwindow hjoins hjoinsOpen)
    |>.trace_isTwoConnected htwo

/-- Every endpoint of a joining segment is a vertex of the joined mixed graph. -/
theorem joinEnds_subset_graph (hs : 0 < s) (hJ : J.Nondeg)
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    endSet joins ⊆ V(u.graph) := by
  intro x hx
  rw [graph, _root_.Graph.vertexSet_union]
  exact Or.inr (by
    rw [_root_.Graph.vertexSet_relabelEdges]
    exact Q.joinEnds_subset_joinedCrosscutOverlay hs hJ hjoins hx)

/-- The complete polygonal joining carrier lies in the joined mixed graph. -/
theorem joins_subset_graph :
    cover joins ⊆ _root_.Graph.pointSet u.graph u.drawing := by
  rw [u.graph_pointSet]
  exact subset_union_right

/-- A joined mixed edge meeting the polygonal joining carrier away from mixed vertices is
absorbed by that carrier. -/
theorem graph_join_subset (hs : 0 < s) (hJ : J.Nondeg)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    ∀ {f : γ}, f ∈ E(u.graph) →
      (_root_.Graph.edgeArc u.drawing f ∩ (cover joins \ V(u.graph))).Nonempty →
      _root_.Graph.edgeArc u.drawing f ⊆ cover joins := by
  intro f hf hmeet
  obtain ⟨z, hzf, hzJoin, hznot⟩ := hmeet
  rcases hf with hfOuter | hfInner
  · exfalso
    have hzOuter : z ∈ srcOuter := by
      rw [← u.outer_pointSet]
      exact _root_.Graph.edgeArc_subset_pointSet hfOuter hzf
    exact (hjoinsOpen hzJoin).2 hzOuter
  · obtain ⟨R, hR, rfl⟩ := hfInner
    have hRInner : u.name R ∈ E(u.innerGraph) := ⟨R, hR, rfl⟩
    have hArc : _root_.Graph.edgeArc u.drawing (u.name R) =
        _root_.Graph.edgeArc segmentDrawing R := by
      calc
        _root_.Graph.edgeArc u.drawing (u.name R) =
            _root_.Graph.edgeArc
              ((Q.joinedCrosscutOverlay J p s epsilon extra joins).relabelDrawing
                u.name segmentDrawing) (u.name R) := by
          simpa only [_root_.Graph.edgeArc] using congrArg
            (fun g : ℝ → Plane => g '' unitInterval) (u.drawing_of_inner hRInner)
        _ = _root_.Graph.edgeArc segmentDrawing R :=
          _root_.Graph.edgeArc_relabelDrawing u.name_inj hR
    rw [hArc]
    apply Q.joinedCrosscutOverlay_join_subset hs hJ hjoins hR
    refine ⟨z, hArc ▸ hzf, hzJoin, ?_⟩
    intro hzLocal
    apply hznot
    rw [graph, _root_.Graph.vertexSet_union]
    exact Or.inr (by rwa [_root_.Graph.vertexSet_relabelEdges])

/-- The trace supported on the polygonal joining carrier occupies that carrier exactly. -/
theorem joinTrace_pointSet (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    _root_.Graph.pointSet
      (_root_.Graph.traceGraph u.graph u.drawing (cover joins)) u.drawing = cover joins :=
  _root_.Graph.pointSet_traceGraph_eq
    (u.graph_isDrawing hs hJ hJgeom hwindow hjoins hjoinsOpen)
    _ u.joins_subset_graph (by
      intro f hf hmeet
      exact u.graph_join_subset hs hJ hjoins hjoinsOpen hf hmeet)

/-- An arc presented by the joining pieces is the exact carrier of a path in the joined mixed
graph. -/
theorem exists_join_trace (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter)
    {x y : Plane} (hxy : x ≠ y) (hxEnd : x ∈ endSet joins)
    (hyEnd : y ∈ endSet joins) (hArc : IsArcBetween (cover joins) x y) :
    ∃ D : List γ, u.graph.IsPath x D y ∧
      _root_.Graph.edgesCover u.drawing D = cover joins := by
  let T := _root_.Graph.traceGraph u.graph u.drawing (cover joins)
  have hTle : T ≤ u.graph := _root_.Graph.traceGraph_le _
  have : u.graph.Finite := u.graph_finite
  have : T.Finite := _root_.Graph.Finite.of_le hTle
  have hpoint : _root_.Graph.pointSet T u.drawing = cover joins :=
    u.joinTrace_pointSet hs hJ hJgeom hwindow hjoins hjoinsOpen
  have hxGraph : x ∈ V(u.graph) := u.joinEnds_subset_graph hs hJ hjoins hxEnd
  have hyGraph : y ∈ V(u.graph) := u.joinEnds_subset_graph hs hJ hjoins hyEnd
  have hxT : x ∈ V(T) := by
    rw [_root_.Graph.traceGraph_vertexSet]
    exact ⟨hxGraph, hArc.left_mem⟩
  have hyT : y ∈ V(T) := by
    rw [_root_.Graph.traceGraph_vertexSet]
    exact ⟨hyGraph, hArc.right_mem⟩
  have hTconn : T.Connected := _root_.Graph.connected_of_isPreconnected_pointSet
    ((u.graph_isDrawing hs hJ hJgeom hwindow hjoins hjoinsOpen).mono hTle)
    (hpoint.symm ▸ hArc.isArc.isConnected.isPreconnected) ⟨x, hxT⟩
  obtain ⟨D, hD⟩ := (hTconn.reaches hxT hyT).exists_isPath
  have hDGraph : u.graph.IsPath x D y := hD.mono hTle
  have hPathArc : IsArcBetween (_root_.Graph.edgesCover u.drawing D) x y :=
    (u.graph_isDrawing hs hJ hJgeom hwindow hjoins hjoinsOpen).path_isArcBetween
      hDGraph (hDGraph.ne_nil hxy)
  have hcoverSub : _root_.Graph.edgesCover u.drawing D ⊆ cover joins := by
    rw [← hpoint]
    exact _root_.Graph.edgesCover_subset_pointSet fun g hg => hD.edge_mem hg
  exact ⟨D, hDGraph,
    hPathArc.eq_of_subset_arc hArc hArc hcoverSub Set.Subset.rfl⟩

/-- Attaching a polygonal joining arc between two old-carrier points makes the entire joined
mixed graph 2-connected. -/
theorem graph_isTwoConnected_of_join (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter)
    (hOldTwo : w.graph.IsTwoConnected)
    {x y : Plane} (hxy : x ≠ y) (hxEnd : x ∈ endSet joins)
    (hyEnd : y ∈ endSet joins) (hxOld : x ∈ _root_.Graph.pointSet w.graph w.drawing)
    (hyOld : y ∈ _root_.Graph.pointSet w.graph w.drawing)
    (hArc : IsArcBetween (cover joins) x y) :
    u.graph.IsTwoConnected := by
  obtain ⟨D, hD, hcover⟩ :=
    u.exists_join_trace hs hJ hJgeom hwindow hjoins hjoinsOpen
      hxy hxEnd hyEnd hArc
  let T := _root_.Graph.traceGraph u.graph u.drawing
    (_root_.Graph.pointSet w.graph w.drawing)
  let C := u.graph.pathGraphOf x D
  have hT2 : T.IsTwoConnected :=
    u.oldTrace_isTwoConnected hs hJ hJgeom hwindow hjoins hjoinsOpen hOldTwo
  have hxGraph : x ∈ V(u.graph) := u.joinEnds_subset_graph hs hJ hjoins hxEnd
  have hyGraph : y ∈ V(u.graph) := u.joinEnds_subset_graph hs hJ hjoins hyEnd
  have hxT : x ∈ V(T) := by
    rw [_root_.Graph.traceGraph_vertexSet]
    exact ⟨hxGraph, hxOld⟩
  have hyT : y ∈ V(T) := by
    rw [_root_.Graph.traceGraph_vertexSet]
    exact ⟨hyGraph, hyOld⟩
  have hTC : T.Compatible C :=
    _root_.Graph.Compatible.of_le_le (_root_.Graph.traceGraph_le _)
      (_root_.Graph.pathGraphOf_le hD.isWalk)
  have hUnion2 : (T.union C).IsTwoConnected :=
    hT2.ear hTC hD.isPathGraph_pathGraphOf hxy hxT hyT
  apply hUnion2.of_le_of_vertexSet_subset
    (_root_.Graph.union_le (_root_.Graph.traceGraph_le _)
      (_root_.Graph.pathGraphOf_le hD.isWalk))
  intro z hz
  rw [_root_.Graph.vertexSet_union]
  have hzPoint : z ∈ _root_.Graph.pointSet u.graph u.drawing :=
    _root_.Graph.vertexSet_subset_pointSet hz
  rw [u.graph_pointSet] at hzPoint
  rcases hzPoint with hzOld | hzJoin
  · exact Or.inl (by
      rw [_root_.Graph.traceGraph_vertexSet]
      exact ⟨hz, hzOld⟩)
  · exact Or.inr (by
      rw [_root_.Graph.pathGraphOf_vertexSet]
      apply (u.graph_isDrawing hs hJ hJgeom hwindow hjoins hjoinsOpen)
        |>.mem_walkVertices_of_mem_edgesCover_walk hD.isWalk hz
      rw [hcover]
      exact hzJoin)

/-- The joined graph remains a plane subdivision extension of the complete old source drawing. -/
theorem source_isPlaneSubdivisionExtension (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    IsPlaneSubdivisionExtension P.src.graph P.src.drawing u.graph u.drawing :=
  (w.source_isPlaneSubdivisionExtension hs hJ hJgeom hwindow).trans
    (u.oldGraph_isPlaneSubdivisionExtension hs hJ hJgeom hwindow hjoins hjoinsOpen)

/-- The joined graph stays in the closed source domain. -/
theorem graph_pointSet_subset (hs : 0 < s)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    _root_.Graph.pointSet u.graph u.drawing ⊆ srcDom := by
  rw [u.graph_pointSet]
  exact Set.union_subset (w.graph_pointSet_subset hs hJgeom hwindow)
    (hjoinsOpen.trans sdiff_subset)

/-- Every joined inner edge is cut either from an old core/crosscut/grid edge or from one of
the polygonal joining segments. -/
theorem joinedInner_edge_source {R : Piece}
    (hR : R ∈ E(Q.joinedCrosscutOverlay J p s epsilon extra joins)) :
    (∃ A ∈ E(Q.crosscutOverlay J p s epsilon extra), R.seg ⊆ A.seg) ∨
      ∃ A ∈ joins, R.seg ⊆ A.seg := by
  exact extendOverlay_edge_source hR

/-- Every joined mixed edge either lies on the wild outer curve or is polygonal with all
nonvertex points in the open source domain. -/
theorem graph_edge_dichotomy (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    ∀ {e : γ}, e ∈ E(u.graph) → _root_.Graph.edgeArc u.drawing e ⊆ srcOuter ∨
      (IsPolygonal (_root_.Graph.edgeArc u.drawing e) ∧
        _root_.Graph.edgeArc u.drawing e \ V(u.graph) ⊆ srcDom \ srcOuter) := by
  intro e he
  rcases he with heOuter | heInner
  · exact Or.inl (by
      intro x hx
      rw [← u.outer_pointSet]
      exact _root_.Graph.edgeArc_subset_pointSet heOuter hx)
  · obtain ⟨R, hR, rfl⟩ := heInner
    have hRInner : u.name R ∈ E(u.innerGraph) := ⟨R, hR, rfl⟩
    have hArc : _root_.Graph.edgeArc u.drawing (u.name R) =
        _root_.Graph.edgeArc segmentDrawing R := by
      calc
        _root_.Graph.edgeArc u.drawing (u.name R) =
            _root_.Graph.edgeArc
              ((Q.joinedCrosscutOverlay J p s epsilon extra joins).relabelDrawing
                u.name segmentDrawing) (u.name R) := by
          simpa only [_root_.Graph.edgeArc] using congrArg
            (fun g : ℝ → Plane => g '' unitInterval) (u.drawing_of_inner hRInner)
        _ = _root_.Graph.edgeArc segmentDrawing R :=
          _root_.Graph.edgeArc_relabelDrawing u.name_inj hR
    rw [hArc]
    refine Or.inr ⟨by rw [edgeArc_segmentDrawing]; exact isPolygonal_segment _ _, ?_⟩
    intro x hx
    have hxSeg : x ∈ R.seg := by
      rw [← edgeArc_segmentDrawing]
      exact hx.1
    rcases joinedInner_edge_source (Q := Q) hR with hOld | hJoin
    · obtain ⟨A, hA, hRA⟩ := hOld
      obtain ⟨-, hAopen⟩ :=
        Q.crosscutOverlay_edge_dichotomy hs hJ hJgeom hwindow extra hA
      apply hAopen
      refine ⟨by
        rw [edgeArc_segmentDrawing]
        exact hRA hxSeg, ?_⟩
      intro hxOldVertex
      apply hx.2
      rw [graph, _root_.Graph.vertexSet_union]
      exact Or.inr (by
        rw [_root_.Graph.vertexSet_relabelEdges]
        exact Q.crosscutOverlayVertices_subset_joinedCrosscutOverlay
          hs hJ hjoins hxOldVertex)
    · obtain ⟨A, hA, hRA⟩ := hJoin
      exact hjoinsOpen (mem_cover_iff.2 ⟨A, hA, hRA hxSeg⟩)

/-- A joined edge meeting an old source cell away from joined vertices is absorbed by that old
source edge. -/
theorem graph_edge_subset (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    ∀ {e : γ}, e ∈ E(P.str.skel) → ∀ {f : γ}, f ∈ E(u.graph) →
      (_root_.Graph.edgeArc u.drawing f ∩ (P.src.cell e \ V(u.graph))).Nonempty →
      _root_.Graph.edgeArc u.drawing f ⊆ _root_.Graph.edgeArc P.src.drawing e := by
  intro e he f hf hmeet
  obtain ⟨z, hzf, hzCell, hznot⟩ := hmeet
  obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
  have heSrc : e ∈ E(P.src.graph) := by rwa [P.src.edgeSet_graph]
  apply (u.source_isPlaneSubdivisionExtension hs hJ hJgeom hwindow hjoins hjoinsOpen).edge_subset
    heSrc hf
  refine ⟨z, hzf, ?_, hznot⟩
  rw [P.src.cell_edge hab] at hzCell
  exact hzCell.1

/-- A join running from the open crosscut to the old nonboundary source carrier makes the
joined carrier connected after deletion of the wild outer curve. -/
theorem graph_isConnected_diff_of_join (hs : 0 < s)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected (P.src.skeletonSet \ srcOuter))
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter)
    {A : Piece} (hA : A ∈ E(localGrid p s (localGridCount s epsilon)))
    (hAJ : A.seg ⊆ J.seg)
    {x y : Plane} (hxJ : x ∈ J.interior)
    (hySource : y ∈ P.src.skeletonSet \ srcOuter)
    (hArc : IsArcBetween (cover joins) x y) :
    IsConnected (_root_.Graph.pointSet u.graph u.drawing \ srcOuter) := by
  let Sset := P.src.skeletonSet \ srcOuter
  let Jset := J.seg \ srcOuter
  let Kset := _root_.Graph.pointSet
    (localGrid p s (localGridCount s epsilon)) segmentDrawing
  have hJinteriorConn : IsConnected J.interior :=
    (convex_openSegment J.1 J.2).isConnected
      ⟨midpoint ℝ J.1 J.2, midpoint_mem_openSegment J.1 J.2⟩
  have hJconn : IsConnected Jset := by
    apply hJinteriorConn.subset_closure
    · intro z hz
      exact ⟨openSegment_subset_segment ℝ _ _ hz, (hJgeom.interior_subset hz).2⟩
    · change J.seg \ srcOuter ⊆ closure (openSegment ℝ J.1 J.2)
      rw [closure_openSegment]
      exact sdiff_subset
  have hKconn : IsConnected Kset :=
    Schoenflies.Graph.IsDrawing.isConnected_pointSet
      (localGrid_isDrawing hs (one_le_localGridCount s epsilon))
      (localGrid_isTwoConnected hs (one_le_localGridCount s epsilon)).connected
  have hKmiss : Kset ⊆ srcOuterᶜ := by
    intro z hzK hzOuter
    have hzCover : z ∈ cover (localGridEdges p s (localGridCount s epsilon)) := by
      simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hzK
    have hzWindow := cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon) hzCover
    exact (hwindow hzWindow).2 hzOuter
  have hcarrier : _root_.Graph.pointSet u.graph u.drawing \ srcOuter =
      ((Sset ∪ Jset) ∪ Kset) ∪ cover joins := by
    ext z
    rw [Set.mem_sdiff, Set.mem_union, Set.mem_union, Set.mem_union,
      Set.mem_sdiff, Set.mem_sdiff]
    constructor
    · rintro ⟨hzGraph, hzNotOuter⟩
      rw [u.graph_pointSet, w.graph_pointSet] at hzGraph
      rcases hzGraph with hzOld | hzJoin
      · rcases hzOld with hzOuter | hzRest
        · exact (hzNotOuter hzOuter).elim
        · rcases hzRest with hzCoreJ | hzGrid
          · rcases hzCoreJ with hzCore | hzJ
            · exact Or.inl (Or.inl (Or.inl ⟨by
                rw [P.skeletonSet_eq_sourceNonboundaryGraph_union]
                exact Or.inl hzCore, hzNotOuter⟩))
            · exact Or.inl (Or.inl (Or.inr ⟨hzJ, hzNotOuter⟩))
          · exact Or.inl (Or.inr (by
              simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hzGrid))
      · exact Or.inr hzJoin
    · rintro (⟨⟨⟨hzSource, hzNotOuter⟩ | ⟨hzJ, hzNotOuter⟩⟩ | hzK⟩ | hzJoin)
      · refine ⟨?_, hzNotOuter⟩
        rw [P.skeletonSet_eq_sourceNonboundaryGraph_union] at hzSource
        rw [u.graph_pointSet, w.graph_pointSet]
        rcases hzSource with hzCore | hzOuter
        · exact Or.inl (Or.inr (Or.inl (Or.inl hzCore)))
        · exact Or.inl (Or.inl hzOuter)
      · exact ⟨by
          rw [u.graph_pointSet, w.graph_pointSet]
          exact Or.inl (Or.inr (Or.inl (Or.inr hzJ))), hzNotOuter⟩
      · exact ⟨by
          rw [u.graph_pointSet, w.graph_pointSet]
          exact Or.inl (Or.inr (Or.inr (by
            simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hzK))), hKmiss hzK⟩
      · exact ⟨by rw [u.graph_pointSet]; exact Or.inr hzJoin,
          (hjoinsOpen hzJoin).2⟩
  have hA1K : A.1 ∈ Kset := by
    apply _root_.Graph.edgeArc_subset_pointSet hA
    rw [edgeArc_segmentDrawing]
    exact left_mem_segment ℝ _ _
  have hA1J : A.1 ∈ Jset :=
    ⟨hAJ (left_mem_segment ℝ _ _), hKmiss hA1K⟩
  have hJK : IsConnected (Jset ∪ Kset) :=
    IsConnected.union ⟨A.1, hA1J, hA1K⟩ hJconn hKconn
  have hJoinConn : IsConnected (cover joins) := hArc.isArc.isConnected
  have hSourceJoin : IsConnected (Sset ∪ cover joins) :=
    IsConnected.union ⟨y, hySource, hArc.right_mem⟩ hsource hJoinConn
  have hxJset : x ∈ Jset :=
    ⟨openSegment_subset_segment ℝ _ _ hxJ, (hJgeom.interior_subset hxJ).2⟩
  have hAll : IsConnected ((Sset ∪ cover joins) ∪ (Jset ∪ Kset)) :=
    IsConnected.union ⟨x, Or.inr hArc.left_mem, Or.inl hxJset⟩ hSourceJoin hJK
  rw [hcarrier]
  convert hAll using 1
  ac_rfl

/-- The joined construction is a complete source extension. -/
theorem isSourceExtension (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter)
    (hOldTwo : w.graph.IsTwoConnected)
    {x y : Plane} (hxy : x ≠ y) (hxEnd : x ∈ endSet joins)
    (hyEnd : y ∈ endSet joins) (hxOld : x ∈ _root_.Graph.pointSet w.graph w.drawing)
    (hyOld : y ∈ _root_.Graph.pointSet w.graph w.drawing)
    (hArc : IsArcBetween (cover joins) x y)
    (hconnected : IsConnected
      (_root_.Graph.pointSet u.graph u.drawing \ srcOuter)) :
    IsSourceExtension P.src srcOuter srcDom u.graph u.drawing where
  finite := u.graph_finite
  isDrawing := u.graph_isDrawing hs hJ hJgeom hwindow hjoins hjoinsOpen
  isTwoConnected := u.graph_isTwoConnected_of_join hs hJ hJgeom hwindow
    hjoins hjoinsOpen hOldTwo hxy hxEnd hyEnd hxOld hyOld hArc
  vertexSet_subset :=
    (u.source_isPlaneSubdivisionExtension hs hJ hJgeom hwindow hjoins hjoinsOpen)
      |>.vertexSet_subset
  skeletonSet_subset :=
    (u.source_isPlaneSubdivisionExtension hs hJ hJgeom hwindow hjoins hjoinsOpen)
      |>.pointSet_subset
  edge_subset := by
    intro e he f hf hmeet
    exact u.graph_edge_subset hs hJ hJgeom hwindow hjoins hjoinsOpen he hf hmeet
  pointSet_subset := u.graph_pointSet_subset hs hJgeom hwindow hjoinsOpen
  edge_dichotomy := by
    intro e he
    exact u.graph_edge_dichotomy hs hJ hJgeom hwindow hjoins hjoinsOpen he
  isConnected := hconnected

end JoinedCrosscutOverlayRelabeling

end SourceNonboundarySegmentCover

/-- The complete output of the boundary-crosscut joining construction. -/
structure JoinedLocalGridSourceExtensionData
    {F : γ} {A : Piece} (r : RefinedSourceFaceCrosscutData P F A)
    (p : Plane) (s epsilon : ℝ) where
  oldOverlay : RefinedCrosscutOverlayData r p s epsilon
  joins : List Piece
  joinedRelabeling :
    SourceNonboundarySegmentCover.JoinedCrosscutOverlayRelabeling
      oldOverlay.relabeling joins
  isSourceExtension :
    IsSourceExtension r.subdivision.pair.src srcOuter srcDom
      joinedRelabeling.graph joinedRelabeling.drawing
  localGrid_subset :
    _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing ⊆
      _root_.Graph.pointSet joinedRelabeling.graph joinedRelabeling.drawing

/-- Construct the manuscript's final polygonal component-joining ear.  A midpoint of the open
crosscut and a point of the connected old nonboundary carrier lie in the same open connected
source domain, so polygonal connectedness supplies a simple joining arc.  Re-overlaying its
segments and attaching its exact trace gives a complete local-grid source extension even when
both crosscut endpoints lie on the wild outer curve. -/
theorem RefinedCrosscutOverlayData.exists_joinedLocalGridSourceExtensionData
    [Infinite γ] {F : γ} {A : Piece} {p : Plane} {s epsilon : ℝ}
    {r : RefinedSourceFaceCrosscutData P F A}
    (o : RefinedCrosscutOverlayData r p s epsilon)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hopen : IsOpen (srcDom \ srcOuter))
    (hconn : IsPreconnected (srcDom \ srcOuter))
    (hsource : IsConnected r.subdivision.pair.src.nonboundary)
    (hA : A ∈ E(localGrid p s (localGridCount s epsilon))) :
    Nonempty (JoinedLocalGridSourceExtensionData r p s epsilon) := by
  let d := r.crosscutData
  let x : Plane := midpoint ℝ d.crosscut.1 d.crosscut.2
  have hxJ : x ∈ d.crosscut.interior := midpoint_mem_openSegment _ _
  have hxOpen : x ∈ srcDom \ srcOuter := r.geometry.interior_subset hxJ
  obtain ⟨y, hyNonboundary⟩ := hsource.nonempty
  have hySource : y ∈ r.subdivision.pair.src.skeletonSet \ srcOuter := by
    rwa [r.subdivision.pair.src_nonboundary_eq] at hyNonboundary
  have hyOpen : y ∈ srcDom \ srcOuter :=
    ⟨r.subdivision.pair.src_isWeaklyAdmissible.skeletonSet_subset hySource.1,
      hySource.2⟩
  have hxy : x ≠ y := by
    intro hxy
    have hxFace : x ∈ P.src.cell F := r.crosscutData.interior_subset_face hxJ
    have hyOldSource : y ∈ P.src.skeletonSet := by
      rw [← r.subdivision.skeletonSet_eq]
      exact hySource.1
    exact Set.disjoint_left.1
      (P.src.disjoint_cell_skeletonSet P.src_isCellDecomposition
        r.crosscutData.face_mem) hxFace (hxy ▸ hyOldSource)
  obtain ⟨vs, hvs, hhead, hlast, hpolyOpen, hpolyArc⟩ :=
    exists_simple_poly_of_isPreconnected hopen hconn hxOpen hyOpen hxy
  let joins := segsOf vs
  have hxPoly : x ∈ poly vs := hpolyArc.left_mem
  have hyPoly : y ∈ poly vs := hpolyArc.right_mem
  have hcover : Schoenflies.cover joins = poly vs :=
    cover_segsOf_eq hxPoly hyPoly hxy
  have hjoins : ∀ R ∈ joins, R.Nondeg := segsOf_nondeg vs
  have hjoinsOpen : Schoenflies.cover joins ⊆ srcDom \ srcOuter := by
    rw [hcover]
    exact hpolyOpen
  have hjoinArc : IsArcBetween (Schoenflies.cover joins) x y := by
    rw [hcover]
    exact hpolyArc
  have hHeadLastNe : vs.head hvs ≠ vs.getLast hvs := by
    rw [hhead, hlast]
    exact hxy
  obtain ⟨hheadEnd, hlastEnd⟩ :=
    head_getLast_mem_endSet_segsOf hvs hHeadLastNe
  have hxEnd : x ∈ endSet joins := by
    rw [← hhead]
    exact hheadEnd
  have hyEnd : y ∈ endSet joins := by
    rw [← hlast]
    exact hlastEnd
  obtain ⟨u⟩ := o.relabeling.exists_joinedRelabeling joins
  have hxOld : x ∈ _root_.Graph.pointSet o.relabeling.graph o.relabeling.drawing := by
    rw [o.relabeling.graph_pointSet]
    exact Or.inr (Or.inl (Or.inr
      (openSegment_subset_segment ℝ _ _ hxJ)))
  have hyOld : y ∈ _root_.Graph.pointSet o.relabeling.graph o.relabeling.drawing :=
    o.relabeling.sourceSkeleton_subset_graph hySource.1
  have hsource' : IsConnected
      (r.subdivision.pair.src.skeletonSet \ srcOuter) := by
    rwa [r.subdivision.pair.src_nonboundary_eq] at hsource
  have hconnected : IsConnected
      (_root_.Graph.pointSet u.graph u.drawing \ srcOuter) :=
    u.graph_isConnected_diff_of_join hs r.geometry hwindow hsource'
      hjoinsOpen hA r.crosscutData.grid_subset hxJ hySource hjoinArc
  exact ⟨{
    oldOverlay := o
    joins := joins
    joinedRelabeling := u
    isSourceExtension :=
      u.isSourceExtension hs r.crosscutData.nondeg r.geometry hwindow
        hjoins hjoinsOpen o.isTwoConnected hxy hxEnd hyEnd hxOld hyOld
        hjoinArc hconnected
    localGrid_subset := o.localGrid_subset.trans (by
      rw [u.graph_pointSet]
      exact subset_union_left)
  }⟩

/-- Complete the boundary-touching local-grid attachment starting only from a bounded source
face and a grid edge whose relative interior lies on a line through that face.  The preliminary
matched subdivision preserves the old source carrier, so connectedness of the original
nonboundary source graph is exactly the connectedness needed by the polygonal joining step. -/
theorem GeneratedPair.exists_joinedLocalGridSourceExtensionData
    [Infinite γ] {F : γ} {A : Piece} {p : Plane} {s epsilon : ℝ}
    (hF : F ∈ P.str.faces) (hFbdd : Bornology.IsBounded (P.src.cell F))
    {a b y : Plane} (hab : a ≠ b)
    (hAline : A.interior ⊆ Plane.line a b ∩ P.src.cell F)
    (hy : y ∈ A.interior)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hopen : IsOpen (srcDom \ srcOuter))
    (hconn : IsPreconnected (srcDom \ srcOuter))
    (hsource : IsConnected P.src.nonboundary)
    (hA : A ∈ E(localGrid p s (localGridCount s epsilon))) :
    Nonempty (Σ r : RefinedSourceFaceCrosscutData P F A,
      JoinedLocalGridSourceExtensionData r p s epsilon) := by
  obtain ⟨⟨r, o⟩⟩ := P.exists_refinedCrosscutOverlayData
    hF hFbdd hab hAline hy hs hwindow hA
  have hrsource : IsConnected r.subdivision.pair.src.nonboundary := by
    rw [r.subdivision.pair.src_nonboundary_eq, r.subdivision.skeletonSet_eq,
      ← P.src_nonboundary_eq]
    exact hsource
  obtain ⟨j⟩ := o.exists_joinedLocalGridSourceExtensionData
    hs hwindow hopen hconn hrsource hA
  exact ⟨⟨r, j⟩⟩

/-- In the actual Schönflies source domain, the hypotheses needed to draw the final joining
arc are automatic consequences of Jordan separation: the closed domain minus its boundary is
the connected open inside region. -/
theorem GeneratedPair.exists_joinedLocalGridSourceExtensionData_inside
    [Infinite γ] {C : Set Plane}
    {P : GeneratedPair S₀ C (C ∪ inside C) tgtOuter tgtDom}
    {F : γ} {A : Piece} {p : Plane} {s epsilon : ℝ}
    (hC : IsSeparating C)
    (hF : F ∈ P.str.faces) (hFbdd : Bornology.IsBounded (P.src.cell F))
    {a b y : Plane} (hab : a ≠ b)
    (hAline : A.interior ⊆ Plane.line a b ∩ P.src.cell F)
    (hy : y ∈ A.interior)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ (C ∪ inside C) \ C)
    (hsource : IsConnected P.src.nonboundary)
    (hA : A ∈ E(localGrid p s (localGridCount s epsilon))) :
    Nonempty (Σ r : RefinedSourceFaceCrosscutData P F A,
      JoinedLocalGridSourceExtensionData r p s epsilon) := by
  apply P.exists_joinedLocalGridSourceExtensionData hF hFbdd hab hAline hy
    hs hwindow
  · rw [union_inside_sdiff]
    exact hC.isOpen_inside
  · rw [union_inside_sdiff]
    exact hC.isConnected_inside.isPreconnected
  · exact hsource
  · exact hA

/-- Every point in the relative interior of a horizontal grid edge has the row's fixed second
coordinate. -/
theorem gridHEdge_interior_snd {xc yc : ℕ → ℝ} {i j : ℕ} {z : Plane}
    (hz : z ∈ (gridHEdge xc yc i j).interior) : z 1 = yc j := by
  change z ∈ openSegment ℝ (gridPt xc yc i j) (gridPt xc yc (i + 1) j) at hz
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨t, -, rfl⟩ := hz
  simp [AffineMap.lineMap_apply, gridPt]

/-- The relative interiors of a local grid's bottom and top leftmost edges are disjoint. -/
theorem localGrid_horizontal_extremes_interior_disjoint
    {p : Plane} {s : ℝ} {k : ℕ} (hs : 0 < s) (hk : 1 ≤ k) :
    Disjoint
      (gridHEdge (localGridX p s k) (localGridY p s k) 0 0).interior
      (gridHEdge (localGridX p s k) (localGridY p s k) 0 k).interior := by
  rw [Set.disjoint_left]
  intro z hzBottom hzTop
  have hzBottomCoord := gridHEdge_interior_snd hzBottom
  have hzTopCoord := gridHEdge_interior_snd hzTop
  have hrows : localGridY p s k 0 ≠ localGridY p s k k :=
    ne_of_lt ((localGridY_strictMono hs hk) (by omega))
  exact hrows (hzBottomCoord.symm.trans hzTopCoord)

/-- If the complete source/grid intersection has at most one point, at least one of two
opposite horizontal grid edges has relative interior disjoint from the source skeleton. -/
theorem GeneratedPair.exists_localGridEdge_interior_disjoint_of_common_subsingleton
    {p : Plane} {s epsilon : ℝ} (hs : 0 < s)
    (hcommon :
      (P.src.skeletonSet ∩
        _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon))
          segmentDrawing).Subsingleton) :
    ∃ A ∈ E(localGrid p s (localGridCount s epsilon)),
      Disjoint A.interior P.src.skeletonSet := by
  classical
  let k := localGridCount s epsilon
  let A₀ := gridHEdge (localGridX p s k) (localGridY p s k) 0 0
  let A₁ := gridHEdge (localGridX p s k) (localGridY p s k) 0 k
  have hk : 1 ≤ k := one_le_localGridCount s epsilon
  have hA₀List : A₀ ∈ localGridEdges p s k := by
    change A₀ ∈ gridEdges (localGridX p s k) (localGridY p s k) k k
    exact gridHEdge_mem_gridEdges (by omega) (Nat.zero_le k) hk
  have hA₁List : A₁ ∈ localGridEdges p s k := by
    change A₁ ∈ gridEdges (localGridX p s k) (localGridY p s k) k k
    exact gridHEdge_mem_gridEdges (by omega) (le_refl k) hk
  have hA₀ : A₀ ∈ E(localGrid p s k) := by
    simpa only [localGrid_eq, pieceListGraph_mem_edgeSet] using hA₀List
  have hA₁ : A₁ ∈ E(localGrid p s k) := by
    simpa only [localGrid_eq, pieceListGraph_mem_edgeSet] using hA₁List
  by_cases hdisj₀ : Disjoint A₀.interior P.src.skeletonSet
  · exact ⟨A₀, hA₀, hdisj₀⟩
  · have hdisj₁ : Disjoint A₁.interior P.src.skeletonSet := by
      by_contra hnot
      rw [Set.disjoint_left] at hdisj₀ hnot
      push Not at hdisj₀ hnot
      obtain ⟨z₀, hz₀Int, hz₀Source⟩ := hdisj₀
      obtain ⟨z₁, hz₁Int, hz₁Source⟩ := hnot
      have hz₀Grid : z₀ ∈ _root_.Graph.pointSet (localGrid p s k) segmentDrawing := by
        rw [localGrid_eq, pieceListGraph_pointSet]
        exact mem_cover_iff.2 ⟨A₀, hA₀List,
          openSegment_subset_segment ℝ _ _ hz₀Int⟩
      have hz₁Grid : z₁ ∈ _root_.Graph.pointSet (localGrid p s k) segmentDrawing := by
        rw [localGrid_eq, pieceListGraph_pointSet]
        exact mem_cover_iff.2 ⟨A₁, hA₁List,
          openSegment_subset_segment ℝ _ _ hz₁Int⟩
      have hzEq : z₀ = z₁ :=
        hcommon ⟨hz₀Source, hz₀Grid⟩ ⟨hz₁Source, hz₁Grid⟩
      exact Set.disjoint_left.1
        (localGrid_horizontal_extremes_interior_disjoint hs hk)
        hz₀Int (hzEq ▸ hz₁Int)
    exact ⟨A₁, hA₁, hdisj₁⟩

/-- In the two-common-point branch, retaining those points explicitly in the raw source/grid
overlay gives the complete local-grid source extension directly. -/
theorem GeneratedPair.exists_localGridSourceExtensionData_of_common_not_subsingleton
    [Infinite γ] {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected P.src.nonboundary)
    (hcommon : ¬(P.src.skeletonSet ∩
      _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon))
        segmentDrawing).Subsingleton) :
    Nonempty (LocalGridSourceExtensionData P p s epsilon) := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hcommon
  obtain ⟨Q⟩ := P.exists_sourceNonboundarySegmentCover
  obtain ⟨w⟩ := Q.exists_localOverlayRelabeling p s epsilon [a, b]
  have commonVertex : ∀ {x : Plane}, x ∈ [a, b] →
      x ∈ P.src.skeletonSet →
      x ∈ _root_.Graph.pointSet
        (localGrid p s (localGridCount s epsilon)) segmentDrawing →
      x ∈ V(w.graph) := by
    intro x hxList hxSource hxGrid
    have hxCover : x ∈ cover (localGridEdges p s (localGridCount s epsilon)) := by
      simpa only [localGrid_eq, pieceListGraph_pointSet] using hxGrid
    have hxWindow : x ∈ Plane.closedSquare p s :=
      SourceNonboundarySegmentCover.cover_localGridEdges_subset_closedSquare hs
        (one_le_localGridCount s epsilon) hxCover
    have hxNotOuter : x ∉ srcOuter := (hwindow hxWindow).2
    have hxCore : x ∈
        _root_.Graph.pointSet P.sourceNonboundaryGraph P.src.drawing := by
      rw [P.skeletonSet_eq_sourceNonboundaryGraph_union] at hxSource
      exact hxSource.resolve_right hxNotOuter
    change x ∈ V(w.outerGraph.union w.innerGraph)
    rw [_root_.Graph.vertexSet_union]
    refine Or.inr ?_
    rw [_root_.Graph.vertexSet_relabelEdges]
    change x ∈ V(overlayGraph (Q.localPieces p s epsilon)
      (attachPoints (Q.localPieces p s epsilon)
        ([a, b] ++ P.sourceNonboundaryGraph.vertexFinset.toList)))
    apply overlayGraph_mem_vertexSet_of_mem_cover (Q.localPieces_nondeg hs)
    · exact mem_attachPoints_of_mem (List.mem_append_left _ hxList)
    · change x ∈ cover (Q.pieces ++
        localGridEdges p s (localGridCount s epsilon))
      rw [cover_append, Q.cover_eq]
      exact Or.inl hxCore
  have haV : a ∈ V(w.graph) := commonVertex (by simp) ha.1 ha.2
  have hbV : b ∈ V(w.graph) := commonVertex (by simp) hb.1 hb.2
  exact ⟨{
    graph := w.graph
    drawing := w.drawing
    isSourceExtension :=
      w.isSourceExtension_of_source_connected_two_common hs hwindow hsource
        hab haV hbV ha.1 hb.1 ha.2 hb.2
    localGrid_subset := w.localGrid_subset_graph
  }⟩

/-- A raw grid edge whose open segment misses the current source skeleton lies in one bounded
source face.  Thus it supplies all of the face-selection data required by the auxiliary
crosscut and joining construction. -/
theorem GeneratedPair.exists_joinedLocalGridSourceExtensionData_of_disjoint_edge
    [Infinite γ] {C : Set Plane}
    {P : GeneratedPair S₀ C (C ∪ inside C) tgtOuter tgtDom}
    {A : Piece} {p : Plane} {s epsilon : ℝ}
    (hC : IsSeparating C)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ (C ∪ inside C) \ C)
    (hsource : IsConnected P.src.nonboundary)
    (hA : A ∈ E(localGrid p s (localGridCount s epsilon)))
    (hdisj : Disjoint A.interior P.src.skeletonSet) :
    Nonempty (Σ F : γ, Σ r : RefinedSourceFaceCrosscutData P F A,
      JoinedLocalGridSourceExtensionData r p s epsilon) := by
  have hAList : A ∈ localGridEdges p s (localGridCount s epsilon) := by
    simpa only [localGrid_eq, pieceListGraph_mem_edgeSet] using hA
  have hAne : A.Nondeg :=
    localGridEdges_nondeg hs (one_le_localGridCount s epsilon) A hAList
  have hADom : A.interior ⊆ C ∪ inside C := by
    intro z hz
    exact (hwindow (SourceNonboundarySegmentCover.cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon)
      (mem_cover_iff.2 ⟨A, hAList, openSegment_subset_segment ℝ _ _ hz⟩))).1
  obtain ⟨F, hF, hAF, -⟩ :=
    P.src_isCellDecomposition.exists_unique_face_subset_cell
      (P.src_isCellDecomposition.cellsAbsorb P.src_isFaceJordan)
      (convex_openSegment A.1 A.2).isPreconnected
      ⟨midpoint ℝ A.1 A.2, midpoint_mem_openSegment A.1 A.2⟩
      hADom hdisj
  have hAline : A.interior ⊆ Plane.line A.1 A.2 ∩ P.src.cell F := by
    intro z hz
    refine ⟨?_, hAF hz⟩
    change z ∈ openSegment ℝ A.1 A.2 at hz
    rw [openSegment_eq_image_lineMap] at hz
    obtain ⟨t, -, rfl⟩ := hz
    exact Plane.lineMap_mem_line A.1 A.2 t
  obtain ⟨⟨r, j⟩⟩ := P.exists_joinedLocalGridSourceExtensionData_inside
    hC hF (P.src_isFaceJordan.isBounded hF) hAne hAline
      (midpoint_mem_openSegment A.1 A.2) hs hwindow hsource hA
  exact ⟨⟨F, r, j⟩⟩

/-- The at-most-one-common-point branch automatically supplies a skeleton-disjoint grid edge,
so the completed face-crosscut and joining construction applies without further choices. -/
theorem GeneratedPair.exists_joinedLocalGridSourceExtensionData_of_common_subsingleton
    [Infinite γ] {C : Set Plane}
    {P : GeneratedPair S₀ C (C ∪ inside C) tgtOuter tgtDom}
    {p : Plane} {s epsilon : ℝ}
    (hC : IsSeparating C)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ (C ∪ inside C) \ C)
    (hsource : IsConnected P.src.nonboundary)
    (hcommon :
      (P.src.skeletonSet ∩
        _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon))
          segmentDrawing).Subsingleton) :
    Nonempty (Σ F : γ, Σ A : Piece,
      Σ r : RefinedSourceFaceCrosscutData P F A,
        JoinedLocalGridSourceExtensionData r p s epsilon) := by
  obtain ⟨A, hA, hdisj⟩ :=
    P.exists_localGridEdge_interior_disjoint_of_common_subsingleton hs hcommon
  obtain ⟨⟨F, r, j⟩⟩ :=
    P.exists_joinedLocalGridSourceExtensionData_of_disjoint_edge
      hC hs hwindow hsource hA hdisj
  exact ⟨⟨F, A, r, j⟩⟩

/-- Exhaustive local-grid attachment.  With two distinct source/grid intersection points the
raw overlay extends the current pair directly.  Otherwise a raw grid edge misses the skeleton
in its relative interior, and a matched endpoint subdivision followed by the crosscut and
polygonal joining ears produces the extension. -/
theorem GeneratedPair.exists_localGridSourceExtensionData_cases
    [Infinite γ] {C : Set Plane}
    {P : GeneratedPair S₀ C (C ∪ inside C) tgtOuter tgtDom}
    {p : Plane} {s epsilon : ℝ}
    (hC : IsSeparating C)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ (C ∪ inside C) \ C)
    (hsource : IsConnected P.src.nonboundary) :
    Nonempty (LocalGridSourceExtensionData P p s epsilon) ∨
      Nonempty (Σ F : γ, Σ A : Piece,
        Σ r : RefinedSourceFaceCrosscutData P F A,
          JoinedLocalGridSourceExtensionData r p s epsilon) := by
  classical
  by_cases hcommon :
      (P.src.skeletonSet ∩
        _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon))
          segmentDrawing).Subsingleton
  · exact Or.inr
      (P.exists_joinedLocalGridSourceExtensionData_of_common_subsingleton
        hC hs hwindow hsource hcommon)
  · exact Or.inl
      (P.exists_localGridSourceExtensionData_of_common_not_subsingleton
        hs hwindow hsource hcommon)

namespace GeneratedPair.SubdivideSetData

/-- A matched finite source-skeleton subdivision is already a stage transition. -/
theorem stageTransition {s : Set Plane} (r : GeneratedPair.SubdivideSetData P s) :
    StageTransition r.pair P r.parent where
  refines_src := r.refines_src
  refines_tgt := r.refines_tgt
  sourceSkeletonSet_subset := by
    rw [r.skeletonSet_eq]
  homeo_eqOn := r.homeo_eqOn

end GeneratedPair.SubdivideSetData

/-- The uniform stage-level output of local-grid attachment, after running forward finite
transfer.  Both geometric branches now return one generated refinement of the original pair,
with admissibility restored and the complete raw local grid in its source skeleton. -/
structure LocalGridForwardStageData {C : Set Plane}
    (P : GeneratedPair S₀ C (C ∪ inside C) tgtOuter tgtDom)
    (p : Plane) (s epsilon : ℝ) where
  pair : GeneratedPair S₀ C (C ∪ inside C) tgtOuter tgtDom
  parent : γ → γ
  transition : StageTransition pair P parent
  src_isAdmissible : pair.src.IsAdmissible C (C ∪ inside C)
  tgt_isAdmissible : pair.tgt.IsAdmissible tgtOuter tgtDom
  localGrid_subset :
    _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing ⊆
      pair.src.skeletonSet

/-- **Local-grid forward successor.** The source/grid intersection dichotomy,
the auxiliary face crosscut, endpoint subdivisions, polygonal joining ear, and forward finite
transfer are all internal. -/
theorem GeneratedPair.exists_localGridForwardStageData
    [Infinite γ] {C : Set Plane}
    {P : GeneratedPair S₀ C (C ∪ inside C) tgtOuter tgtDom}
    {p : Plane} {s epsilon : ℝ}
    (hC : IsSeparating C)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ (C ∪ inside C) \ C)
    (hsource : IsConnected P.src.nonboundary) :
    Nonempty (LocalGridForwardStageData P p s epsilon) := by
  rcases P.exists_localGridSourceExtensionData_cases hC hs hwindow hsource with
    hdirect | hrefined
  · obtain ⟨d⟩ := hdirect
    obtain ⟨T, par, hT⟩ :=
      finite_transfer_toward_square d.isSourceExtension
    exact ⟨{
      pair := T
      parent := par
      transition := hT.stageTransition
      src_isAdmissible := hT.src_isAdmissible
      tgt_isAdmissible := hT.tgt_isAdmissible
      localGrid_subset := by
        rw [hT.skeletonSet_eq]
        exact d.localGrid_subset
    }⟩
  · obtain ⟨⟨F, A, r, j⟩⟩ := hrefined
    obtain ⟨T, par, hT⟩ :=
      finite_transfer_toward_square j.isSourceExtension
    exact ⟨{
      pair := T
      parent := r.subdivision.parent ∘ par
      transition := hT.stageTransition.trans r.subdivision.stageTransition
      src_isAdmissible := hT.src_isAdmissible
      tgt_isAdmissible := hT.tgt_isAdmissible
      localGrid_subset := by
        rw [hT.skeletonSet_eq]
        exact j.localGrid_subset
    }⟩

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/SourceJoining.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/QuantitativeForwardStages.lean ======
section


/-!
# Quantitative forward local-grid stages

The local-grid attachment supplies a complete raw grid in the source skeleton.
This module turns that containment into the pointwise source-star estimate used by
`prop:shrinking-stars`, and records that the target face mesh from the preceding reverse stage
survives the forward refinement.
-/

open Metric Set

namespace Schoenflies

variable {γ : Type*} [Nonempty γ] {S₀ : CellStructure γ} {C : Set Plane}
  {P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1)}

/-- The frame of a positive local-grid square is contained in its raw grid carrier. -/
theorem localGrid_frame_subset {p : Plane} {s : ℝ} {k : ℕ}
    (hs : 0 < s) (hk : 1 ≤ k) :
    Plane.closedSquare p s \ Plane.openSquare p s ⊆
      cover (localGridEdges p s k) := by
  intro z hz
  have hclosed := hz.1
  rw [Plane.closedSquare_eq_inter] at hclosed
  have hopen := hz.2
  rw [Plane.openSquare_eq_inter] at hopen
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hclosed
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, not_and_or, not_lt] at hopen
  rcases hopen with hX | hY
  · rcases hX with hleft | hright
    · exact mem_cover_of_coord_eq hs hk (Nat.zero_le k) hz.1 (by
        rw [localGridX_zero]
        linarith [hclosed.1.1])
    · exact mem_cover_of_coord_eq hs hk (le_refl k) hz.1 (by
        rw [localGridX_last hk]
        linarith [hclosed.1.2])
  · rcases hY with hbottom | htop
    · exact mem_cover_of_coord_eq' hs hk (Nat.zero_le k) hz.1 (by
        rw [localGridY_zero]
        linarith [hclosed.2.1])
    · exact mem_cover_of_coord_eq' hs hk (le_refl k) hz.1 (by
        rw [localGridY_last hk]
        linarith [hclosed.2.2])

namespace LocalGridForwardStageData

variable {p : Plane} {s epsilon : ℝ}
  (w : LocalGridForwardStageData P p s epsilon)

/-- Every new source face incident with a point in the open grid window stays inside that
window.  Its connected open cell cannot cross the grid's outer frame, which is now part of the
source skeleton. -/
theorem face_subset_openSquare (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ (C ∪ inside C) \ C)
    {x : Plane} (hx : x ∈ Plane.openSquare p s)
    {F : γ} (hF : F ∈ w.pair.str.faces)
    (hsub : w.pair.str.sub (w.pair.src.carrier x) F) :
    w.pair.src.cell F ⊆ Plane.openSquare p s := by
  have hxClosed : x ∈ Plane.closedSquare p s := by
    change Plane.supDist x p ≤ s
    exact hx.le
  have hxDom : x ∈ C ∪ inside C := (hwindow hxClosed).1
  have hxCell : x ∈ w.pair.src.cell (w.pair.src.carrier x) :=
    w.pair.src_isCellDecomposition.mem_cell_carrier hxDom
  have hxClosure : x ∈ closure (w.pair.src.cell F) :=
    w.pair.src_isCellDecomposition.mem_closure_face
      (w.pair.src_isCellDecomposition.mem_cells_carrier hxDom) hF hsub hxCell
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.isOpen_iff.1 (Plane.isOpen_openSquare p s) x hx
  obtain ⟨y, hyFace, hyDist⟩ := Metric.mem_closure_iff.1 hxClosure ρ hρ
  have hyOpen : y ∈ Plane.openSquare p s := hball (by
    rw [mem_ball, dist_comm]
    exact hyDist)
  have hfrontier : frontier (Plane.openSquare p s) ⊆ w.pair.src.skeletonSet := by
    intro z hz
    apply w.localGrid_subset
    rw [localGrid_eq, pieceListGraph_pointSet]
    exact localGrid_frame_subset hs (one_le_localGridCount s epsilon)
      (frontier_openSquare_subset p s hz)
  exact subset_of_isPreconnected_of_frontier_disjoint
    (Plane.isOpen_openSquare p s)
    (w.pair.src_isFaceJordan.isConnected hF).isPreconnected
    ((w.pair.src.disjoint_cell_skeletonSet
      w.pair.src_isCellDecomposition hF).mono_right hfrontier)
    ⟨y, hyFace, hyOpen⟩

/-- Every source face incident with a point in the open window has closed diameter at most the
chosen local-grid mesh bound. -/
theorem diam_closure_face_le (hs : 0 < s) (hepsilon : 0 < epsilon)
    (hwindow : Plane.closedSquare p s ⊆ (C ∪ inside C) \ C)
    {x : Plane} (hx : x ∈ Plane.openSquare p s)
    {F : γ} (hF : F ∈ w.pair.str.faces)
    (hsub : w.pair.str.sub (w.pair.src.carrier x) F) :
    diam (closure (w.pair.src.cell F)) ≤ epsilon := by
  rw [Metric.diam_closure]
  apply Metric.diam_le_of_forall_dist_le hepsilon.le
  intro y hy z hz
  apply le_of_lt
  refine lt_trans ?_ (localGridCount_spec (s := s) hepsilon)
  apply dist_lt_of_avoiding_localGrid (p := p) hs
    (one_le_localGridCount s epsilon)
    (w.pair.src_isFaceJordan.isConnected hF).isPreconnected
    ((w.face_subset_openSquare hs hwindow hx hF hsub).trans fun q hq => by
      change Plane.supDist q p ≤ s
      exact hq.le)
  · intro q hq hqGrid
    exact Set.disjoint_left.1
      (w.pair.src.disjoint_cell_skeletonSet
        w.pair.src_isCellDecomposition hF) hq
      (w.localGrid_subset (by
        rw [localGrid_eq, pieceListGraph_pointSet]
        exact hqGrid))
  · exact hy
  · exact hz

/-- **`lem:grid-star-estimate`.** At a point in the open grid window, the new source star has
diameter at most twice the selected mesh bound. -/
theorem diam_sourceStar_le (hC : IsSeparating C)
    (hs : 0 < s) (hepsilon : 0 < epsilon)
    (hwindow : Plane.closedSquare p s ⊆ (C ∪ inside C) \ C)
    {x : Plane} (hx : x ∈ Plane.openSquare p s) :
    diam (w.pair.src.star (w.pair.src.carrier x)) ≤ 2 * epsilon := by
  have hxClosed : x ∈ Plane.closedSquare p s := by
    change Plane.supDist x p ≤ s
    exact hx.le
  have hxDom : x ∈ C ∪ inside C := (hwindow hxClosed).1
  exact w.pair.src_isCellDecomposition.diam_star_le
    w.pair.str_combInvariants (isBounded_union_inside hC)
    (w.pair.src_isCellDecomposition.mem_cells_carrier hxDom)
    (fun F hF hsub => w.diam_closure_face_le hs hepsilon hwindow hx hF hsub)

omit [Nonempty γ] in
/-- A target face-mesh estimate survives the forward local-grid stage. -/
theorem targetFaceMesh {bound : ℝ} (hmesh : TargetFaceMesh P bound) :
    TargetFaceMesh w.pair bound :=
  hmesh.refine w.transition.refines_tgt

end LocalGridForwardStageData

omit [Nonempty γ] in
/-- The window used by quantitative refinement automatically satisfies every geometric
hypothesis of the local-grid forward constructor. -/
theorem GeneratedPair.exists_localGridForwardStageData_window [Infinite γ]
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (hC : IsSeparating C) {p : Plane} (hp : p ∈ inside C)
    {windowEpsilon meshEpsilon : ℝ}
    (hwindowEpsilon : 0 < windowEpsilon) (_hmeshEpsilon : 0 < meshEpsilon)
    (hsource : IsConnected P.src.nonboundary) :
    Nonempty (LocalGridForwardStageData P p
      (windowRadius C windowEpsilon p) meshEpsilon) := by
  have hpC : p ∉ C := fun hpC => inside_subset_compl hp hpC
  have hs : 0 < windowRadius C windowEpsilon p :=
    windowRadius_pos hC.isJordanCurve.isCompact
      hC.isJordanCurve.nonempty hpC
  have hwindow : window C windowEpsilon p ⊆ (C ∪ inside C) \ C := by
    intro x hx
    have hxInside := window_subset_inside hC.isJordanCurve.isCompact
      hC.isJordanCurve.nonempty hC hp hwindowEpsilon hx
    exact ⟨Or.inr hxInside, inside_subset_compl hxInside⟩
  exact P.exists_localGridForwardStageData hC hs hwindow hsource

/-- One quantitative forward successor: the local-grid refinement together with
the target face-mesh estimate inherited from the preceding reverse stage. -/
structure QuantitativeForwardStage
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (p : Plane) (windowEpsilon meshEpsilon targetBound : ℝ) where
  forward : LocalGridForwardStageData P p
    (windowRadius C windowEpsilon p) meshEpsilon
  targetFaceMesh : TargetFaceMesh forward.pair targetBound

namespace QuantitativeForwardStage

variable {p : Plane} {windowEpsilon meshEpsilon targetBound : ℝ}
  (w : QuantitativeForwardStage P p windowEpsilon meshEpsilon targetBound)

/-- The generated pair at the forward successor. -/
abbrev pair : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1) :=
  w.forward.pair

/-- The shared parent map to the preceding stage. -/
abbrev parent : γ → γ := w.forward.parent

omit [Nonempty γ] in
/-- The forward successor exposes the common transition interface. -/
theorem transition : StageTransition w.pair P w.parent := w.forward.transition

/-- The local-grid estimate in the window form used by `prop:shrinking-stars`. -/
theorem diam_sourceStar_le (hC : IsSeparating C)
    (hp : p ∈ inside C)
    (hwindowEpsilon : 0 < windowEpsilon) (hmeshEpsilon : 0 < meshEpsilon)
    {x : Plane} (hx : x ∈ openWindow C windowEpsilon p) :
    diam (w.pair.src.star (w.pair.src.carrier x)) ≤ 2 * meshEpsilon := by
  have hwindow : window C windowEpsilon p ⊆ (C ∪ inside C) \ C := by
    intro z hz
    have hzInside := window_subset_inside hC.isJordanCurve.isCompact
      hC.isJordanCurve.nonempty hC hp hwindowEpsilon hz
    exact ⟨Or.inr hzInside, inside_subset_compl hzInside⟩
  exact w.forward.diam_sourceStar_le hC
    (windowRadius_pos hC.isJordanCurve.isCompact hC.isJordanCurve.nonempty
      (fun hpC => inside_subset_compl hp hpC))
    hmeshEpsilon hwindow hx

end QuantitativeForwardStage

omit [Nonempty γ] in
/-- Construct a quantitative forward successor from any target face-mesh estimate on the
preceding stage. -/
theorem GeneratedPair.exists_quantitativeForwardStage [Infinite γ]
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (hC : IsSeparating C) {p : Plane} (hp : p ∈ inside C)
    {windowEpsilon meshEpsilon targetBound : ℝ}
    (hwindowEpsilon : 0 < windowEpsilon) (hmeshEpsilon : 0 < meshEpsilon)
    (hsource : IsConnected P.src.nonboundary)
    (hmesh : TargetFaceMesh P targetBound) :
    Nonempty (QuantitativeForwardStage P p windowEpsilon meshEpsilon targetBound) := by
  obtain ⟨w⟩ := P.exists_localGridForwardStageData_window hC hp
    hwindowEpsilon hmeshEpsilon hsource
  exact ⟨{ forward := w, targetFaceMesh := w.targetFaceMesh hmesh }⟩

/-- One complete quantitative successor consists of the uniform reverse target refinement and
the pointwise forward source-grid refinement. -/
structure QuantitativeSuccessor
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (anchors : List Plane) (p : Plane)
    (windowEpsilon sourceBound targetBound : ℝ) where
  reverse : QuantitativeReverseStage P anchors targetBound
  forward : QuantitativeForwardStage reverse.pair p windowEpsilon sourceBound
    reverse.overlay.delta

namespace QuantitativeSuccessor

variable {anchors : List Plane} {p : Plane}
  {windowEpsilon sourceBound targetBound : ℝ}
  (w : QuantitativeSuccessor P anchors p windowEpsilon sourceBound targetBound)

/-- The generated pair at the end of the two half-steps. -/
abbrev pair : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1) :=
  w.forward.pair

/-- The composite shared parent map to the preceding full stage. -/
abbrev parent : γ → γ := w.reverse.parent ∘ w.forward.parent

omit [Nonempty γ] in
/-- The reverse and forward transitions compose to one full-stage transition. -/
theorem transition : StageTransition w.pair P w.parent :=
  w.forward.transition.trans w.reverse.transition

omit [Nonempty γ] in
/-- The uniform target-star estimate survives the following forward refinement. -/
theorem diam_targetStar_lt {σ : γ} (hσ : σ ∈ w.pair.str.cells) :
    diam (w.pair.tgt.star σ) < targetBound := by
  have hstar := TargetFaceMesh.diam_star_lt w.forward.targetFaceMesh hσ
  linarith [w.reverse.delta_lt_half_bound]

/-- The pointwise source-star estimate at every point caught by this stage's window. -/
theorem diam_sourceStar_le (hC : IsSeparating C) (hp : p ∈ inside C)
    (hwindowEpsilon : 0 < windowEpsilon) (hsourceBound : 0 < sourceBound)
    {x : Plane} (hx : x ∈ openWindow C windowEpsilon p) :
    diam (w.pair.src.star (w.pair.src.carrier x)) ≤ 2 * sourceBound :=
  w.forward.diam_sourceStar_le hC hp hwindowEpsilon hsourceBound hx

end QuantitativeSuccessor

omit [Nonempty γ] in
/-- **Quantitative successor.** Starting from any generated stage, construct a
refinement with the requested target-star bound and a source-star bound throughout the selected
window. -/
theorem GeneratedPair.exists_quantitativeSuccessor [Infinite γ]
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (hC : IsSeparating C) (hcycle : S₀.OuterEdgesFormCycle)
    (anchors : List Plane) {p : Plane} (hp : p ∈ inside C)
    {windowEpsilon sourceBound targetBound : ℝ}
    (hwindowEpsilon : 0 < windowEpsilon) (hsourceBound : 0 < sourceBound)
    (htargetBound : 0 < targetBound) :
    Nonempty (QuantitativeSuccessor P anchors p
      windowEpsilon sourceBound targetBound) := by
  obtain ⟨r⟩ := exists_quantitativeReverseStage P
    hC hcycle anchors htargetBound
  obtain ⟨f⟩ := r.pair.exists_quantitativeForwardStage hC hp
    hwindowEpsilon hsourceBound
    r.overlay.transfer.src_isAdmissible.isConnected_nonboundary r.targetFaceMesh
  exact ⟨{ reverse := r, forward := f }⟩

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/QuantitativeForwardStages.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/QuantitativeRecursion.lean ======
section


/-!
# The recursive quantitative stage construction

This module iterates the two-sided quantitative successor. Window centres are
read from a recurrent sequence and all three quantitative parameters use a dyadic scale.
-/

open Filter Metric Set

namespace Schoenflies

variable {γ : Type*} {S₀ : CellStructure γ} {C : Set Plane}

/-- The external choices needed by the quantitative recursion.  `centreBase` will be wrapped
by `recur`, so every one of its values occurs at arbitrarily late stages. -/
structure QuantitativeSchedule (C : Set Plane) where
  centreBase : ℕ → Plane
  centreBase_mem : ∀ n, centreBase n ∈ inside C
  anchors : ℕ → List Plane

namespace QuantitativeSchedule

variable (q : QuantitativeSchedule C)

/-- The recurrent centre used at stage `n`. -/
def centre (n : ℕ) : Plane := recur q.centreBase n

theorem centre_mem (n : ℕ) : q.centre n ∈ inside C := q.centreBase_mem _

end QuantitativeSchedule

/-- The dyadic window and source-mesh scale at successor `n`. -/
noncomputable def dyadicScale (n : ℕ) : ℝ := ((2 : ℝ) ^ n)⁻¹ / 2

theorem dyadicScale_pos (n : ℕ) : 0 < dyadicScale n := by
  rw [dyadicScale]
  positivity

theorem tendsto_dyadicScale : Tendsto dyadicScale atTop (nhds 0) := by
  change Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹ / 2) atTop (nhds 0)
  simpa only [zero_div] using tendsto_two_pow_neg.div_const (2 : ℝ)

/-- The target bound leaves an inessential factor four for the initial-stage estimate. -/
noncomputable def dyadicTargetBound (n : ℕ) : ℝ := 4 * dyadicScale n

theorem dyadicTargetBound_pos (n : ℕ) : 0 < dyadicTargetBound n :=
  mul_pos (by norm_num) (dyadicScale_pos n)

theorem tendsto_dyadicTargetBound :
    Tendsto dyadicTargetBound atTop (nhds 0) := by
  change Tendsto (fun n => 4 * dyadicScale n) atTop (nhds 0)
  simpa only [mul_zero] using tendsto_const_nhds.mul tendsto_dyadicScale

/-- A target-star bound indexed by the actual stages.  The initial pair receives one coarse
bound; every successor uses the estimate established when it was constructed. -/
noncomputable def quantitativeTargetEps : ℕ → ℝ
  | 0 => 4
  | n + 1 => dyadicTargetBound n

theorem tendsto_quantitativeTargetEps :
    Tendsto quantitativeTargetEps atTop (nhds 0) := by
  apply (tendsto_add_atTop_iff_nat (f := quantitativeTargetEps) 1).mp
  simpa only [quantitativeTargetEps] using tendsto_dyadicTargetBound

variable [Infinite γ]
  (P₀ : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
  (hC : IsSeparating C) (hcycle : S₀.OuterEdgesFormCycle)
  (q : QuantitativeSchedule C)

/-- Choose a quantitative successor at stage `n`. -/
noncomputable def scheduledQuantitativeSuccessor
    (n : ℕ)
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1)) :
    QuantitativeSuccessor P (q.anchors n) (q.centre n)
      (dyadicScale n) (dyadicScale n) (dyadicTargetBound n) :=
  Classical.choice (P.exists_quantitativeSuccessor hC hcycle (q.anchors n)
    (q.centre_mem n) (dyadicScale_pos n) (dyadicScale_pos n)
      (dyadicTargetBound_pos n))

/-- The recursively chosen generated pairs. -/
noncomputable def quantitativeStage : ℕ →
    GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1) :=
  fun n => Nat.rec P₀
    (fun k P => (scheduledQuantitativeSuccessor hC hcycle q k P).pair) n

@[simp] theorem quantitativeStage_zero :
    quantitativeStage P₀ hC hcycle q 0 = P₀ := rfl

@[simp] theorem quantitativeStage_succ (n : ℕ) :
    quantitativeStage P₀ hC hcycle q (n + 1) =
      (scheduledQuantitativeSuccessor hC hcycle q n
        (quantitativeStage P₀ hC hcycle q n)).pair := by
  rfl

/-- The composite parent map selected at successor `n`. -/
noncomputable def quantitativeParent (n : ℕ) : γ → γ :=
  (scheduledQuantitativeSuccessor hC hcycle q n
    (quantitativeStage P₀ hC hcycle q n)).parent

/-- Consecutive recursively chosen stages satisfy the common transition interface. -/
theorem quantitativeTransition (n : ℕ) :
    StageTransition
      (quantitativeStage P₀ hC hcycle q (n + 1))
      (quantitativeStage P₀ hC hcycle q n)
      (quantitativeParent P₀ hC hcycle q n) := by
  rw [quantitativeStage_succ]
  exact (scheduledQuantitativeSuccessor hC hcycle q n
    (quantitativeStage P₀ hC hcycle q n)).transition

/-- Every noninitial target star satisfies the scheduled dyadic bound. -/
theorem quantitativeStage_diam_targetStar_lt (n : ℕ) {σ : γ}
    (hσ : σ ∈ (quantitativeStage P₀ hC hcycle q (n + 1)).str.cells) :
    diam ((quantitativeStage P₀ hC hcycle q (n + 1)).tgt.star σ) <
      dyadicTargetBound n := by
  rw [quantitativeStage_succ] at hσ ⊢
  exact (scheduledQuantitativeSuccessor hC hcycle q n
    (quantitativeStage P₀ hC hcycle q n)).diam_targetStar_lt hσ

/-- Every target star satisfies the stage-indexed uniform bound, including stage zero. -/
theorem quantitativeStage_diam_targetStar_le (n : ℕ) {σ : γ}
    (hσ : σ ∈ (quantitativeStage P₀ hC hcycle q n).str.cells) :
    diam ((quantitativeStage P₀ hC hcycle q n).tgt.star σ) ≤
      quantitativeTargetEps n := by
  cases n with
  | zero =>
      have hstar : P₀.tgt.star σ ⊆ Plane.closedSquare 0 1 :=
        (P₀.tgt_isCellDecomposition.star_subset_closure_domain
          P₀.str_combInvariants).trans
            (Plane.isClosed_closedSquare 0 1).closure_subset
      have hsquare : Plane.closedSquare 0 1 ⊆ ball (0 : Plane) 2 := by
        simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using
          (Plane.closedSquare_subset_ball (c := (0 : Plane)) (ρ := 2) (by norm_num))
      change diam (P₀.tgt.star σ) ≤ 4
      calc
        diam (P₀.tgt.star σ) ≤ 2 * (2 : ℝ) :=
          Metric.diam_le_of_subset_closedBall (by norm_num)
            (hstar.trans (hsquare.trans ball_subset_closedBall))
        _ = 4 := by norm_num
  | succ n =>
      exact (quantitativeStage_diam_targetStar_lt P₀ hC hcycle q n hσ).le

/-- At every point caught by the stage-`n` window, the successor source star satisfies the
scheduled dyadic bound. -/
theorem quantitativeStage_diam_sourceStar_le (n : ℕ) {x : Plane}
    (hx : x ∈ openWindow C (dyadicScale n) (q.centre n)) :
    diam ((quantitativeStage P₀ hC hcycle q (n + 1)).src.star
      ((quantitativeStage P₀ hC hcycle q (n + 1)).src.carrier x)) ≤
        2 * dyadicScale n := by
  rw [quantitativeStage_succ]
  exact (scheduledQuantitativeSuccessor hC hcycle q n
    (quantitativeStage P₀ hC hcycle q n)).diam_sourceStar_le
      hC (q.centre_mem n) (dyadicScale_pos n) (dyadicScale_pos n) hx

/-- Source stars at a fixed point shrink monotonically through all later recursive stages. -/
theorem quantitativeStage_sourceStar_subset_of_le {n m : ℕ} (hnm : n ≤ m)
    {x : Plane} (hx : x ∈ C ∪ inside C) :
    (quantitativeStage P₀ hC hcycle q m).src.star
        ((quantitativeStage P₀ hC hcycle q m).src.carrier x) ⊆
      (quantitativeStage P₀ hC hcycle q n).src.star
        ((quantitativeStage P₀ hC hcycle q n).src.carrier x) := by
  induction m, hnm using Nat.le_induction with
  | base => exact subset_rfl
  | @succ m hnm ih =>
      exact ((quantitativeTransition P₀ hC hcycle q m).refines_src.star_carrier_subset
        (quantitativeStage P₀ hC hcycle q (m + 1)).str_combInvariants
        (quantitativeStage P₀ hC hcycle q m).src_isCellDecomposition
        (quantitativeStage P₀ hC hcycle q (m + 1)).src_isCellDecomposition hx).trans ih

/-- Metric density of the base centre sequence inside the Jordan domain. -/
def QuantitativeSchedule.CentresDense (q : QuantitativeSchedule C) : Prop :=
  ∀ x ∈ inside C, ∀ δ : ℝ, 0 < δ →
    ∃ k, Plane.supDist (q.centreBase k) x < δ

/-- A canonical schedule obtained by taking a dense sequence in the open Jordan domain.
The auxiliary anchor list may be empty: each target-mesh constructor adds whatever fresh
boundary anchors it needs. -/
noncomputable def denseQuantitativeSchedule (hC : IsSeparating C) :
    QuantitativeSchedule C := by
  have : Nonempty (inside C) := hC.isConnected_inside.nonempty.to_subtype
  exact
    { centreBase := fun n => (TopologicalSpace.denseSeq (inside C) n : Plane)
      centreBase_mem := fun n => (TopologicalSpace.denseSeq (inside C) n).property
      anchors := fun _ => [] }

theorem denseQuantitativeSchedule_centresDense (hC : IsSeparating C) :
    (denseQuantitativeSchedule hC).CentresDense := by
  have : Nonempty (inside C) := hC.isConnected_inside.nonempty.to_subtype
  intro x hx δ hδ
  obtain ⟨k, hk⟩ :=
    (TopologicalSpace.denseRange_denseSeq (inside C)).exists_dist_lt
      (⟨x, hx⟩ : inside C) hδ
  refine ⟨k, lt_of_le_of_lt (Plane.supDist_eq_dist_le _ _) ?_⟩
  rw [dist_comm] at hk
  simpa only [denseQuantitativeSchedule, Subtype.dist_eq] using hk

/-- The recurrent dense windows and dyadic mesh bounds force pointwise convergence of the
source-star diameters. -/
theorem tendsto_quantitativeStage_diam_sourceStar
    (hdense : q.CentresDense) {x : Plane} (hx : x ∈ inside C) :
    Tendsto (fun n => diam ((quantitativeStage P₀ hC hcycle q n).src.star
      ((quantitativeStage P₀ hC hcycle q n).src.carrier x))) atTop (nhds 0) := by
  apply Metric.tendsto_atTop.2
  intro η hη
  have hxC : x ∉ C := fun hxC => inside_subset_compl hx hxC
  have hr : 0 < supRadius C x :=
    supRadius_pos hC.isJordanCurve.isCompact hC.isJordanCurve.nonempty hxC
  obtain ⟨k, hk⟩ := hdense x hx (supRadius C x / 8) (by positivity)
  have hthreshold : 0 < min (supRadius C x / 8) (η / 2) := by positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 tendsto_dyadicScale
    _ hthreshold
  obtain ⟨n, hnN₀, hncentre⟩ := exists_le_recur_eq q.centreBase k N₀
  have hnscaleDist := hN₀ n hnN₀
  have hnscale : dyadicScale n < min (supRadius C x / 8) (η / 2) := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (dyadicScale_pos n)] at hnscaleDist
    exact hnscaleDist
  have hnwindow : x ∈ openWindow C (dyadicScale n) (q.centre n) := by
    apply mem_openWindow_of_supDist_lt hC.isJordanCurve.isCompact
      hC.isJordanCurve.nonempty
    · rw [QuantitativeSchedule.centre, hncentre]
      exact hk
    · exact hnscale.trans_le (min_le_left _ _)
  have hnstar := quantitativeStage_diam_sourceStar_le P₀ hC hcycle q n hnwindow
  refine ⟨n + 1, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg diam_nonneg]
  exact lt_of_le_of_lt
    (Metric.diam_mono
      (quantitativeStage_sourceStar_subset_of_le P₀ hC hcycle q hm (Or.inr hx))
      ((quantitativeStage P₀ hC hcycle q (n + 1)).src_isCellDecomposition.isBounded_star
        (quantitativeStage P₀ hC hcycle q (n + 1)).str_combInvariants
        (isBounded_union_inside hC)))
    (lt_of_le_of_lt hnstar (by
      have := hnscale.trans_le (min_le_right _ _)
      linarith))

/-- The complete quantitative recursion, in the exact interface consumed by the limit-map
construction. -/
noncomputable def quantitativeStageSequence
    (hbase : S₀.CombInvariants) (hdense : q.CentresDense) :
    StageSequence γ S₀ C where
  stage := quantitativeStage P₀ hC hcycle q
  par := quantitativeParent P₀ hC hcycle q
  transition := quantitativeTransition P₀ hC hcycle q
  eps := quantitativeTargetEps
  diam_tgtStar_le := quantitativeStage_diam_targetStar_le P₀ hC hcycle q
  tendsto_eps := tendsto_quantitativeTargetEps
  tendsto_diam_srcStar := by
    intro x hx
    exact tendsto_quantitativeStage_diam_sourceStar P₀ hC hcycle q hdense hx
  base := hbase
  isSeparating := hC

/-- The recursion with its canonical dense schedule.  No convergence hypothesis remains in
this interface. -/
noncomputable def denseQuantitativeStageSequence (hbase : S₀.CombInvariants) :
    StageSequence γ S₀ C :=
  quantitativeStageSequence P₀ hC hcycle (denseQuantitativeSchedule hC) hbase
    (denseQuantitativeSchedule_centresDense hC)

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/QuantitativeRecursion.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/InitialOuterCycle.lean ======
section


/-!
# The initial distinguished outer graph is a simple cycle

Reverse finite transfer ultimately needs only the local fact that at most two distinguished
outer edges meet at a vertex. `Schoenflies.GeneratedStructure.outerEdgesFormCycle` propagates
the stronger and more natural invariant that the complete outer edge set is one simple cycle.
This module supplies its base case for the concrete initial hexagon.

## Blueprint

* `Schoenflies.outerEdgesFormCycle_initialStructure` — the distinguished outer graph of the
  initial matched cellulation is its six-edge simple cycle.
-/

open Set
open scoped Graph

namespace Schoenflies

open Graph

/-- One oriented side of the initial hexagonal outer graph. -/
theorem initOuter_isLink_edge (i : Fin 6) :
    initOuter.IsLink (.edge i) (.vert i) (.vert (i + 1)) :=
  ⟨⟨i, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- Incidence in the initial outer graph is membership among an outer edge's two ends. -/
theorem initOuter_inc_iff {e x : InitialCell} :
    initOuter.Inc e x ↔
      e ∈ InitialCell.outerEdges ∧ (x = e.ends.1 ∨ x = e.ends.2) := by
  constructor
  · rintro ⟨y, he, hxy⟩
    rcases hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨he, Or.inl rfl⟩
    · exact ⟨he, Or.inr rfl⟩
  · rintro ⟨⟨i, rfl⟩, rfl | rfl⟩
    · exact (initOuter_isLink_edge i).inc_left
    · exact (initOuter_isLink_edge i).inc_right

/-- The five-edge complementary path to outer edge zero. -/
theorem isPath_initOuter_complement :
    initOuter.IsPath (.vert 0)
      [.edge 5, .edge 4, .edge 3, .edge 2, .edge 1] (.vert 1) := by
  refine .cons (initOuter_isLink_edge 5).symm
    (.cons (initOuter_isLink_edge 4).symm
      (.cons (initOuter_isLink_edge 3).symm
        (.cons (initOuter_isLink_edge 2).symm
          (Graph.IsPath.single (initOuter_isLink_edge 1).symm (by simp)) ?_) ?_) ?_) ?_
  all_goals
    simp [Graph.walkVertices, Graph.coveredVertices,
      initOuter_inc_iff, InitialCell.outerEdges, InitialCell.ends]

/-- The initial distinguished outer edge set is exactly the six-edge hexagonal cycle. -/
theorem outerEdgesFormCycle_initialStructure : initialStructure.OuterEdgesFormCycle := by
  refine ⟨.edge 0, .vert 0, .vert 1,
    [.edge 5, .edge 4, .edge 3, .edge 2, .edge 1], ?_, ?_⟩
  · exact ⟨initOuter_isLink_edge 0, isPath_initOuter_complement, by simp⟩
  · ext c
    change c ∈ InitialCell.outerEdges ↔
      c ∈ [InitialCell.edge 0, .edge 5, .edge 4, .edge 3, .edge 2, .edge 1]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · intro hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨_, rfl⟩

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/InitialOuterCycle.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/InitialGenerated.lean ======
section


/-!
# Stage 0: the initial pair as a `GeneratedPair`

`Schoenflies/FiniteTransfer.lean` defines `Schoenflies.GeneratedPair`, the object every stage of
the Schönflies recursion is and that `thm:finite-transfer` consumes and produces. Nothing built
one. This module builds the first: the initial matched pair of `prop:initial-pair`, which is
generated from itself by the empty sequence of elementary operations.

## What has to be shown

The two realizations, the skeleton homeomorphism and weak admissibility are all in
`Schoenflies/InitialPair.lean` and `Schoenflies/InitialPairFixed.lean` already, or one step from
what is there. The work is the two `IsCellDecomposition` fields — assertion (i) of
`lem:cellulation-invariants` — and they are the same work twice, because both realizations have
the same shape: a `HexData` whose six outer arcs form a Jordan curve and whose chord is a
crosscut of it. So assertion (i) is proved **once**, for an arbitrary `HexData` carrying that
crosscut configuration (`Schoenflies.HexData.isCellDecomposition`), and instantiated on each
side. The same is true of weak admissibility (`Schoenflies.HexData.isWeaklyAdmissible`).

The four clauses go as follows.

* `nonempty` — the seven 0-cells are points; the seven open 1-cells are arcs minus their two
  endpoints (`IsArcBetween.nonempty_diff`); the two 2-cells are the two sides of the crosscut,
  nonempty by `thm:general-crosscut`.
* `disjoint` — fifteen cells, but only five kinds of pair. Two vertices are distinct points;
  a vertex misses every open edge it is not an end of (`HexData.mem_outer_iff`,
  `.mem_chord_iff`), and is an end of the ones it does meet; two open edges are disjoint by the
  two meeting conditions of `HexData`; every 1- or 0-cell lies on the skeleton and every 2-cell
  is inside the curve and off the crosscut; and the two 2-cells are the two sides of one
  crosscut.
* `iUnion_eq` — the 0-cells and open 1-cells reassemble the skeleton `C ∪ P`
  (`HexData.iUnion_cellSet`), and the two 2-cells exhaust `D ∖ P`
  (`thm:general-crosscut`), so together they are `C ∪ D`.
* `closure_eq` — a finite case check against `Schoenflies.initSub`, the base value of `≼_abs`
  that the blueprint fixes. The four `initSub_iff_*` lemmas below read it off, and then the only
  topology needed is `closure (A ∖ {p, q}) = A` for an arc (`IsArcBetween.closure_diff`) and the
  closure of a crosscut side (`Schoenflies.crosscut_cell_partition`).

## The input is `InitialData`, not `AnchoredInitialData`

`AnchoredInitialData` adds exactly two fields, `a ∈ 𝒜` and `b ∈ 𝒜`. Nothing in `GeneratedPair`
mentions the anchor set: the anchoring is what lets a *later* stage run a fresh crosscut into `a`
or `b`, and it is read off `AnchoredInitialData.stronglyAccessible_a` at that point. So the pair
is built from `InitialData` — the weaker input — and
`Schoenflies.AnchoredInitialData.generatedPair` is the one-line specialisation for a consumer
holding the anchored form.

## Blueprint

* `Schoenflies.combInvariants_initialStructure` — `lem:cellulation-invariants` (iii), (v), (vi)
  and abstract (viii) for the base structure: the base case of
  `Schoenflies.GeneratedStructure.combInvariants`, which the whole recursion needs.
* `Schoenflies.initSub_iff_vert`, `.._edge`, `.._chord`, `.._face` — the base value of `≼_abs`
  (tex 1590–1602) read as "the subcells of each cell are exactly these".
* `Schoenflies.HexData.isCellDecomposition` — `lem:cellulation-invariants`(i) for either
  realization of `prop:initial-pair`, with `HexData.iUnion_cellSet`,
  `HexData.biUnion_of_three_edges` and `HexData.biUnion_faceCells` as its two reassembly steps.
* `Schoenflies.HexData.isWeaklyAdmissible` — `def:admissible-graph` minus the connectedness
  clause, for either realization.
* `Schoenflies.InitialData.generatedPair`, `Schoenflies.AnchoredInitialData.generatedPair` —
  `def:generated-structure` at stage 0: `prop:initial-pair` is a generated matched cellulation.
* `Schoenflies.HexData.isOpen_cellSet_face`,
  `Schoenflies.InitialData.isOpen_sourceRealization_cell_face`,
  `.isOpen_targetRealization_cell_face` — openness of the two 2-cells: the hypothesis
  `lem:cellulation-invariants`(viii) takes and `IsCellDecomposition` does not record.
* `Schoenflies.infinite_initialCell` — the base case meets the recursion: `thm:finite-transfer`
  needs `[Infinite γ]`, and `InitialCell` supplies it through its spare constructor `aux`.
* `Schoenflies.modelCurve_union_inside` — `S ∪ Int(S) = Q`, the closed target domain.
* `Schoenflies.InitialData.generatedPair_src_isAdmissible`, `.generatedPair_tgt_isAdmissible` —
  the *strong* form of
  `def:admissible-graph` on both sides, which the initial pair does satisfy
  (`rem:intermediate-disconnection` waives it only at intermediate stages).
* `Schoenflies.IsArcBetween.closure_diff` — general; belongs in `Schoenflies/Subarc.lean`.
-/

open Metric Set Topology unitInterval
open scoped Graph

namespace Schoenflies

open Graph

/-! ### An arc is the closure of its interior

General, and stated nowhere on `main`: `Schoenflies/Subarc.lean` has the two endpoint lemmas and
`IsArcBetween.isConnected_diff`, but not the closure identity itself. The integrator should hoist
this next to `IsArcBetween.right_mem_closure_diff`. -/

/-- **An arc is the closure of its interior.** The arc is compact, hence closed, so the closure
of the interior is inside it; conversely the interior is inside its own closure and each of the
two endpoints is a limit of it. -/
theorem IsArcBetween.closure_diff {A : Set Plane} {p q : Plane} (h : IsArcBetween A p q) :
    closure (A \ {p, q}) = A := by
  refine Subset.antisymm (h.isArc.isClosed.closure_subset_iff.2 sdiff_subset) fun z hz => ?_
  by_cases hzp : z = p
  · exact hzp ▸ h.left_mem_closure_diff
  by_cases hzq : z = q
  · exact hzq ▸ h.right_mem_closure_diff
  exact subset_closure ⟨hz, by rintro (rfl | rfl) <;> simp_all⟩

/-! ### The cells of the initial structure, and `≼_abs`

`initialStructure` declares every one of `InitialCell`'s four *named* constructors a cell. The
fifth, `InitialCell.aux`, is the spare supply of fresh names that `def:generated-structure`
needs and that `thm:finite-transfer` asks for as `[Infinite γ]`; no `aux` name is a cell.

`recOnCells` is the shape every clause of assertion (i) below uses: case analysis on a *cell*,
with the spare names ruled out by the membership hypothesis the clause already carries. -/

/-- The spare names are not cells: `cells` is `vertices ∪ edges ∪ faces`, and each of those is a
range of one of the four named constructors. -/
theorem aux_notMem_cells (n : ℕ) : (InitialCell.aux n) ∉ initialStructure.cells :=
  aux_notMem_cellNames n

theorem mem_cells_initialStructure_of_vert (i : Fin 6) :
    (InitialCell.vert i) ∈ initialStructure.cells := Or.inl (Or.inl ⟨i, rfl⟩)

theorem mem_cells_initialStructure_of_edge (i : Fin 6) :
    (InitialCell.edge i) ∈ initialStructure.cells := Or.inl (Or.inr (Or.inl ⟨i, rfl⟩))

theorem mem_cells_initialStructure_of_chord :
    InitialCell.chord ∈ initialStructure.cells := Or.inl (Or.inr (Or.inr rfl))

theorem mem_cells_initialStructure_of_face (k : Bool) :
    (InitialCell.face k) ∈ initialStructure.cells := Or.inr ⟨k, rfl⟩

/-- The four named constructors are cell names. -/
theorem mem_cellNames_of_vert (i : Fin 6) : (InitialCell.vert i) ∈ cellNames :=
  Or.inl (Or.inl ⟨i, rfl⟩)

theorem mem_cellNames_of_edge (i : Fin 6) : (InitialCell.edge i) ∈ cellNames :=
  Or.inl (Or.inr (Or.inl ⟨i, rfl⟩))

theorem mem_cellNames_chord : InitialCell.chord ∈ cellNames := Or.inl (Or.inr (Or.inr rfl))

theorem mem_cellNames_of_face (k : Bool) : (InitialCell.face k) ∈ cellNames := Or.inr ⟨k, rfl⟩

/-- Every cell of a 2-cell's boundary walk is a cell. -/
theorem mem_cells_of_mem_faceCells {k : Bool} {c : InitialCell} (h : c ∈ faceCells k) :
    c ∈ initialStructure.cells := by
  cases k <;>
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
          | exact mem_cells_initialStructure_of_vert _
          | exact mem_cells_initialStructure_of_edge _
          | exact mem_cells_initialStructure_of_chord

/-- **Case analysis on a cell of the initial structure.** The four named constructors exhaust
the cells; the spare `aux` names are excluded by the membership hypothesis. -/
def recOnCells {motive : InitialCell → Sort*} {c : InitialCell}
    (hc : c ∈ initialStructure.cells) (hv : ∀ i, motive (.vert i)) (he : ∀ i, motive (.edge i))
    (hch : motive .chord) (hf : ∀ k, motive (.face k)) : motive c := by
  match c with
  | .vert i => exact hv i
  | .edge i => exact he i
  | .chord => exact hch
  | .face k => exact hf k
  | .aux n => exact absurd hc (aux_notMem_cells n)

/-- A `face` name is never a 0-cell or a 1-cell. -/
theorem face_notMem_faceCells {k l : Bool} : InitialCell.face k ∉ faceCells l := by
  cases l <;> simp [faceCells]

/-- The subcells of a 0-cell are itself alone. -/
theorem initSub_iff_vert {i : Fin 6} {c : InitialCell} :
    initSub c (.vert i) ↔ c = .vert i := by
  refine ⟨fun h => ?_, fun h => by subst h; exact initSub_refl (mem_cellNames_of_vert i)⟩
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨k, hk, -⟩
  · exact h
  · exact absurd h (by simp [InitialCell.edges])
  · exact absurd hk (by simp)

/-- The subcells of an outer 1-cell are itself and its two ends. -/
theorem initSub_iff_edge {i : Fin 6} {c : InitialCell} :
    initSub c (.edge i) ↔ c = .edge i ∨ c = .vert i ∨ c = .vert (i + 1) := by
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h | h⟩ | ⟨k, hk, -⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd hk (by simp)
  · rintro (rfl | rfl | rfl)
    · exact initSub_refl (mem_cellNames_of_edge i)
    · exact (initSub_ends (InitialCell.edge_mem_edges i)).1
    · exact (initSub_ends (InitialCell.edge_mem_edges i)).2

/-- The subcells of the crosscut are itself and its two ends. -/
theorem initSub_iff_chord {c : InitialCell} :
    initSub c .chord ↔ c = .chord ∨ c = .vert 1 ∨ c = .vert 4 := by
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h | h⟩ | ⟨k, hk, -⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd hk (by simp)
  · rintro (rfl | rfl | rfl)
    · exact initSub_refl mem_cellNames_chord
    · exact (initSub_ends InitialCell.chord_mem_edges).1
    · exact (initSub_ends InitialCell.chord_mem_edges).2

/-- The subcells of a 2-cell are itself together with the cells of its boundary walk. -/
theorem initSub_iff_face {k : Bool} {c : InitialCell} :
    initSub c (.face k) ↔ c = .face k ∨ c ∈ faceCells k := by
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨l, hl, hmem⟩)
    · exact Or.inl h
    · exact absurd h (by simp [InitialCell.edges])
    · cases hl; exact Or.inr hmem
  · rintro (rfl | h)
    · exact initSub_refl (mem_cellNames_of_face k)
    · exact initSub_face h

/-! ### The combinatorial invariants at the base

`Schoenflies.GeneratedStructure.combInvariants` propagates `lem:cellulation-invariants` (iii),
(v), (vi) and abstract (viii) along the two elementary operations *given the base case*. This is
the base case. Assertion (vi) is `Schoenflies.outerEdgeUniqueFace_initialStructure`, already on
`main`; the other seven clauses are read off `initSub`. -/

/-- **The combinatorial invariants hold for the initial structure.** The base case of
`Schoenflies.GeneratedStructure.combInvariants`, hence of `GeneratedPair.combInvariants`. -/
theorem combInvariants_initialStructure : initialStructure.CombInvariants where
  sub_mem_left := by
    rintro c d (⟨rfl, hc⟩ | ⟨hd, rfl | rfl⟩ | ⟨k, rfl, hmem⟩)
    · exact hc
    · exact Or.inl (Or.inl (InitialCell.ends_mem_vertices hd).1)
    · exact Or.inl (Or.inl (InitialCell.ends_mem_vertices hd).2)
    · exact mem_cells_of_mem_faceCells hmem
  sub_mem_right := by
    rintro c d (⟨-, hd⟩ | ⟨hd, -⟩ | ⟨k, rfl, -⟩)
    · exact hd
    · exact Or.inl (Or.inr hd)
    · exact mem_cells_initialStructure_of_face k
  sub_refl := fun {_} hc => initSub_refl hc
  sub_isLink := by
    rintro f a b ⟨hf, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    exacts [(initSub_ends hf).1, (initSub_ends hf).2]
  face_maximal := by
    rintro F τ ⟨k, rfl⟩ h
    rcases h with ⟨h, -⟩ | ⟨he, hends⟩ | ⟨l, rfl, hmem⟩
    · exact h.symm
    · -- both ends of a 1-cell are 0-cells, and a 2-cell name is neither
      rcases he with ⟨j, rfl⟩ | rfl <;> simp [InitialCell.ends] at hends
    · exact absurd hmem face_notMem_faceCells
  nonboundary_edge := by
    rintro F ⟨k, rfl⟩
    refine ⟨.chord, InitialCell.chord_mem_edges, by simp [InitialCell.outerEdges], ?_⟩
    exact initSub_face (by cases k <;> simp [faceCells])
  mem_face := by
    rintro c hc
    -- every cell appears among the subcells of one of the two 2-cells
    cases c with
    | aux n => exact absurd hc (aux_notMem_cells n)
    | vert i =>
      refine ⟨.face (![true, false, false, false, true, true] i), ⟨_, rfl⟩, initSub_face ?_⟩
      fin_cases i <;> simp [faceCells]
    | edge i =>
      refine ⟨.face (![true, false, false, false, true, true] i), ⟨_, rfl⟩, initSub_face ?_⟩
      fin_cases i <;> simp [faceCells]
    | chord => exact ⟨.face false, ⟨_, rfl⟩, initSub_face (by simp [faceCells])⟩
    | face k => exact ⟨.face k, ⟨k, rfl⟩, initSub_refl (mem_cellNames_of_face k)⟩
  outerEdge_unique := outerEdgeUniqueFace_initialStructure

/-! ### The open cells of a `HexData`

Everything assertion (i) needs about the fifteen realized open cells, stated for an arbitrary
`HexData` so that the source and the target realization are served by one proof. Nothing in this
section mentions the crosscut configuration; that enters only for the two 2-cells. -/

namespace HexData

variable (H : HexData)

@[simp] theorem cellSet_vert (i : Fin 6) : H.cellSet (.vert i) = {H.pos i} := rfl

@[simp] theorem cellSet_edge (i : Fin 6) :
    H.cellSet (.edge i) = H.outer i '' I \ {H.pos i, H.pos (i + 1)} := rfl

@[simp] theorem cellSet_chord : H.cellSet .chord = H.chordSet \ {H.pos 1, H.pos 4} := rfl

@[simp] theorem cellSet_face (k : Bool) :
    H.cellSet (.face k) = inside (H.arcOf k ∪ H.chordSet) := rfl

theorem cellSet_edge_subset (i : Fin 6) : H.cellSet (.edge i) ⊆ H.outer i '' I := sdiff_subset

theorem cellSet_edge_subset_outerArcs (i : Fin 6) : H.cellSet (.edge i) ⊆ H.outerArcs :=
  (H.cellSet_edge_subset i).trans (Set.subset_iUnion (fun i : Fin 6 => H.outer i '' I) i)

theorem cellSet_chord_subset : H.cellSet .chord ⊆ H.chordSet := sdiff_subset

theorem pos_mem_outerArcs (i : Fin 6) : H.pos i ∈ H.outerArcs :=
  Set.mem_iUnion.2 ⟨i, H.pos_mem_outer i⟩

/-- **The 1-cells are nonempty**: an arc has more points than its two endpoints. -/
theorem nonempty_cellSet_edge (i : Fin 6) : (H.cellSet (.edge i)).Nonempty :=
  (H.isArcBetween_outer i).nonempty_diff

theorem nonempty_cellSet_chord : (H.cellSet .chord).Nonempty :=
  H.isArcBetween_chordSet.nonempty_diff

/-- **A closed 1-cell is the drawn edge**: an arc is the closure of its interior. -/
theorem closure_cellSet_edge (i : Fin 6) :
    closure (H.cellSet (.edge i)) = H.outer i '' I :=
  (H.isArcBetween_outer i).closure_diff

theorem closure_cellSet_chord : closure (H.cellSet .chord) = H.chordSet :=
  H.isArcBetween_chordSet.closure_diff

/-- **A 0-cell never lies on an open 1-cell.** A vertex on a drawn outer edge is one of its two
ends (`HexData.mem_outer_iff`), and the open edge is exactly the drawn edge without them. -/
theorem pos_notMem_cellSet_edge (k i : Fin 6) : H.pos k ∉ H.cellSet (.edge i) := by
  rintro ⟨hz, hne⟩
  rcases H.mem_outer_iff hz with rfl | rfl
  exacts [hne (Or.inl rfl), hne (Or.inr rfl)]

theorem pos_notMem_cellSet_chord (k : Fin 6) : H.pos k ∉ H.cellSet .chord := by
  rintro ⟨hz, hne⟩
  rcases H.mem_chord_iff hz with rfl | rfl
  exacts [hne (Or.inl rfl), hne (Or.inr rfl)]

/-- **Two distinct open outer 1-cells are disjoint.** The two edges meet only at points that are
ends of both, and those are removed. -/
theorem disjoint_cellSet_edge {i j : Fin 6} (hij : i ≠ j) :
    Disjoint (H.cellSet (.edge i)) (H.cellSet (.edge j)) := by
  rw [Set.disjoint_left]
  rintro z ⟨hzi, hne⟩ ⟨hzj, -⟩
  exact hne (H.outer_meet i j hij ⟨hzi, hzj⟩).1

/-- **The open crosscut misses every open outer 1-cell.** -/
theorem disjoint_cellSet_edge_chord (i : Fin 6) :
    Disjoint (H.cellSet (.edge i)) (H.cellSet .chord) := by
  rw [Set.disjoint_left]
  rintro z ⟨hzi, -⟩ ⟨hzc, hne⟩
  exact hne (H.chord_meet i ⟨hzc, hzi⟩)

/-- A point of a drawn outer edge is on the open edge or is one of its two ends. -/
theorem mem_cellSet_edge_or {i : Fin 6} {z : Plane} (hz : z ∈ H.outer i '' I) :
    z ∈ H.cellSet (.edge i) ∨ z = H.pos i ∨ z = H.pos (i + 1) := by
  by_cases h : z ∈ ({H.pos i, H.pos (i + 1)} : Set Plane)
  · rcases h with h | h
    exacts [Or.inr (Or.inl h), Or.inr (Or.inr h)]
  · exact Or.inl ⟨hz, h⟩

/-- A point of the crosscut is on the open crosscut or is one of its two ends. -/
theorem mem_cellSet_chord_or {z : Plane} (hz : z ∈ H.chordSet) :
    z ∈ H.cellSet .chord ∨ z = H.pos 1 ∨ z = H.pos 4 := by
  by_cases h : z ∈ ({H.pos 1, H.pos 4} : Set Plane)
  · rcases h with h | h
    exacts [Or.inr (Or.inl h), Or.inr (Or.inr h)]
  · exact Or.inl ⟨hz, h⟩

/-- **The 0-cells and the open 1-cells reassemble the skeleton `C ∪ P`.** -/
theorem iUnion_cellSet (H : HexData) :
    (⋃ c : InitialCell, H.cellSet c) =
      (H.outerArcs ∪ H.chordSet) ∪ (H.cellSet (.face false) ∪ H.cellSet (.face true)) := by
  refine Subset.antisymm (Set.iUnion_subset fun c => ?_) fun z hz => ?_
  · cases c with
    | vert i =>
      rintro z rfl
      exact Or.inl (Or.inl (H.pos_mem_outerArcs i))
    | edge i => exact fun z hz => Or.inl (Or.inl (H.cellSet_edge_subset_outerArcs i hz))
    | chord => exact fun z hz => Or.inl (Or.inr (H.cellSet_chord_subset hz))
    | aux n => exact Set.empty_subset _
    | face k =>
      cases k
      exacts [fun z hz => Or.inr (Or.inl hz), fun z hz => Or.inr (Or.inr hz)]
  · rcases hz with (hz | hz) | (hz | hz)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
      rcases H.mem_cellSet_edge_or hi with h | rfl | rfl
      exacts [Set.mem_iUnion.2 ⟨.edge i, h⟩, Set.mem_iUnion.2 ⟨.vert i, rfl⟩,
        Set.mem_iUnion.2 ⟨.vert (i + 1), rfl⟩]
    · rcases H.mem_cellSet_chord_or hz with h | rfl | rfl
      exacts [Set.mem_iUnion.2 ⟨.chord, h⟩, Set.mem_iUnion.2 ⟨.vert 1, rfl⟩,
        Set.mem_iUnion.2 ⟨.vert 4, rfl⟩]
    · exact Set.mem_iUnion.2 ⟨.face false, hz⟩
    · exact Set.mem_iUnion.2 ⟨.face true, hz⟩

/-- **Three consecutive outer edges and the crosscut reassemble their union.** The two 2-cells of
the initial structure differ only in *which* three outer edges bound them, so the union over the
cells of a boundary walk is computed once, for an arbitrary set `F` of cells presented as the
four vertices, the three edges and the crosscut. -/
theorem biUnion_of_three_edges (H : HexData) (F : Set InitialCell) {i j l : Fin 6}
    (hij : i + 1 = j) (hjl : j + 1 = l)
    (hmem : ∀ c ∈ F, c = .vert i ∨ c = .vert j ∨ c = .vert l ∨ c = .vert (l + 1) ∨
      c = .edge i ∨ c = .edge j ∨ c = .edge l ∨ c = .chord)
    (hvi : InitialCell.vert i ∈ F) (hvj : InitialCell.vert j ∈ F)
    (hvl : InitialCell.vert l ∈ F) (hvl1 : InitialCell.vert (l + 1) ∈ F)
    (hei : InitialCell.edge i ∈ F) (hej : InitialCell.edge j ∈ F)
    (hel : InitialCell.edge l ∈ F) (hch : InitialCell.chord ∈ F)
    (hv1 : InitialCell.vert 1 ∈ F) (hv4 : InitialCell.vert 4 ∈ F) :
    (⋃ c ∈ F, H.cellSet c)
      = (H.outer i '' I ∪ (H.outer j '' I ∪ H.outer l '' I)) ∪ H.chordSet := by
  refine Subset.antisymm (Set.iUnion₂_subset fun c hc => ?_) fun z hz => ?_
  · rcases hmem c hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rintro z rfl; exact Or.inl (Or.inl (H.pos_mem_outer i))
    · rintro z rfl; exact Or.inl (Or.inl (H.pos_mem_outer_of_succ hij))
    · rintro z rfl; exact Or.inl (Or.inr (Or.inl (H.pos_mem_outer_of_succ hjl)))
    · rintro z rfl; exact Or.inl (Or.inr (Or.inr (H.pos_succ_mem_outer l)))
    · exact fun z hz => Or.inl (Or.inl (H.cellSet_edge_subset i hz))
    · exact fun z hz => Or.inl (Or.inr (Or.inl (H.cellSet_edge_subset j hz)))
    · exact fun z hz => Or.inl (Or.inr (Or.inr (H.cellSet_edge_subset l hz)))
    · exact fun z hz => Or.inr (H.cellSet_chord_subset hz)
  · rcases hz with (hz | hz | hz) | hz
    · rcases H.mem_cellSet_edge_or hz with h | rfl | rfl
      exacts [Set.mem_iUnion₂.2 ⟨_, hei, h⟩, Set.mem_iUnion₂.2 ⟨_, hvi, rfl⟩,
        Set.mem_iUnion₂.2 ⟨InitialCell.vert (i + 1), by rw [hij]; exact hvj, rfl⟩]
    · rcases H.mem_cellSet_edge_or hz with h | rfl | rfl
      exacts [Set.mem_iUnion₂.2 ⟨_, hej, h⟩, Set.mem_iUnion₂.2 ⟨_, hvj, rfl⟩,
        Set.mem_iUnion₂.2 ⟨InitialCell.vert (j + 1), by rw [hjl]; exact hvl, rfl⟩]
    · rcases H.mem_cellSet_edge_or hz with h | rfl | rfl
      exacts [Set.mem_iUnion₂.2 ⟨_, hel, h⟩, Set.mem_iUnion₂.2 ⟨_, hvl, rfl⟩,
        Set.mem_iUnion₂.2 ⟨_, hvl1, rfl⟩]
    · rcases H.mem_cellSet_chord_or hz with h | rfl | rfl
      exacts [Set.mem_iUnion₂.2 ⟨_, hch, h⟩, Set.mem_iUnion₂.2 ⟨_, hv1, rfl⟩,
        Set.mem_iUnion₂.2 ⟨_, hv4, rfl⟩]

/-- **The cells of a 2-cell's boundary walk reassemble `Aₖ ∪ P`.** The blueprint declares
`faceCells k` to be the subcells of `Rₖ`; geometrically that union is exactly the boundary curve
of `Rₖ`, which is what `closure_eq` has to match at a 2-cell. -/
theorem biUnion_faceCells (H : HexData) (k : Bool) :
    (⋃ c ∈ faceCells k, H.cellSet c) = H.arcOf k ∪ H.chordSet := by
  cases k
  · rw [HexData.arcOf_false]
    refine H.biUnion_of_three_edges _ (i := 1) (j := 2) (l := 3) (by decide) (by decide)
      (fun c hc => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [faceCells, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    all_goals (simp only [faceCells, Set.mem_insert_iff, Set.mem_singleton_iff]; decide)
  · rw [HexData.arcOf_true]
    refine H.biUnion_of_three_edges _ (i := 4) (j := 5) (l := 0) (by decide) (by decide)
      (fun c hc => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [faceCells, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    all_goals (simp only [faceCells, Set.mem_insert_iff, Set.mem_singleton_iff]; decide)

/-! ### Assertion (i) and `def:admissible-graph`, for either realization

Both realizations of `prop:initial-pair` are a `HexData` whose six outer arcs form a Jordan curve
and whose chord is a crosscut of it. Everything that distinguishes assertion (i) from bookkeeping
is `thm:general-crosscut`, in the packaged form `Schoenflies.crosscut_cell_partition`: the two
2-cells are open, nonempty, disjoint from each other and from the open crosscut, they exhaust
`D ∖ P` together with it, and the closure of each is itself together with its own boundary
curve. -/

/-- **`lem:cellulation-invariants`(i) for a realization of the initial structure.** The open cells
are nonempty and pairwise disjoint, they cover `C ∪ D`, and every closed cell is the union of its
open subcells for the base value of `≼_abs` the blueprint fixes.

The three hypotheses are exactly `thm:general-crosscut`'s: the chord is a crosscut of the outer
cycle, the two boundary arcs are the two arcs it cuts the outer cycle into, and the crosscut has
collars. On the source side they are `InitialData.isCrosscut`, `.isCutPair` and
`.hasArcCollarsSource`; on the target side `.isCrosscutTarget`, `.isCutPairTarget` and
`.hasArcCollarsTarget`. -/
theorem isCellDecomposition (H : HexData)
    (hcross : IsCrosscut H.outerArcs H.chordSet (H.pos 1) (H.pos 4))
    (hcut : IsCutPair H.outerArcs (H.pos 1) (H.pos 4) (H.arcOf false) (H.arcOf true))
    (hcollars : HasArcCollars (inside H.outerArcs) H.chordSet) :
    H.realization.IsCellDecomposition (H.outerArcs ∪ inside H.outerArcs) := by
  obtain ⟨hsplit, hdisj12, hdisj1P, hdisj2P, -, -, hne1, hne2, hcl1, hcl2⟩ :=
    crosscut_cell_partition forall_isSeparating_of_isJordanCurve hcross hcut hcollars
  -- the four facts about the two 2-cells, indexed by the label
  have hface : ∀ k : Bool, H.cellSet (.face k) ⊆ inside H.outerArcs := by
    intro k z hz
    rw [hsplit]
    cases k
    exacts [Or.inl (Or.inl hz), Or.inl (Or.inr hz)]
  have hfaceOuter : ∀ k : Bool, Disjoint (H.cellSet (.face k)) H.outerArcs := by
    intro k
    rw [Set.disjoint_left]
    exact fun z hz hzo => (hface k hz).1 hzo
  have hfaceChord : ∀ k : Bool, Disjoint (H.cellSet (.face k)) (H.cellSet .chord) := by
    intro k; cases k; exacts [hdisj1P, hdisj2P]
  have hfaceNe : ∀ k : Bool, (H.cellSet (.face k)).Nonempty := by
    intro k; cases k; exacts [hne1, hne2]
  have hfaceCl : ∀ k : Bool,
      closure (H.cellSet (.face k)) = H.cellSet (.face k) ∪ (H.arcOf k ∪ H.chordSet) := by
    intro k; cases k; exacts [hcl1, hcl2]
  -- the mixed-dimension disjointness facts, stated once
  have hvertEdge : ∀ k i : Fin 6, Disjoint (H.cellSet (.vert k)) (H.cellSet (.edge i)) := by
    intro k i
    rw [Set.disjoint_left]
    rintro z rfl h
    exact H.pos_notMem_cellSet_edge k i h
  have hvertChord : ∀ k : Fin 6, Disjoint (H.cellSet (.vert k)) (H.cellSet .chord) := by
    intro k
    rw [Set.disjoint_left]
    rintro z rfl h
    exact H.pos_notMem_cellSet_chord k h
  have hvertFace : ∀ (k : Fin 6) (l : Bool),
      Disjoint (H.cellSet (.vert k)) (H.cellSet (.face l)) := by
    intro k l
    rw [Set.disjoint_left]
    rintro z rfl h
    exact (hface l h).1 (H.pos_mem_outerArcs k)
  have hedgeFace : ∀ (i : Fin 6) (l : Bool),
      Disjoint (H.cellSet (.edge i)) (H.cellSet (.face l)) :=
    fun i l => (hfaceOuter l).symm.mono_left (H.cellSet_edge_subset_outerArcs i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- every open cell is nonempty
    rintro c hc
    cases c with
    | aux n => exact absurd hc (aux_notMem_cells n)
    | vert i => exact ⟨H.pos i, rfl⟩
    | edge i => exact H.nonempty_cellSet_edge i
    | chord => exact H.nonempty_cellSet_chord
    | face k => exact hfaceNe k
  · -- distinct open cells are disjoint
    rintro c d hc hd hcd
    cases c with
    | aux n => exact absurd hc (aux_notMem_cells n)
    | vert k =>
      cases d with
      | aux n => exact absurd hd (aux_notMem_cells n)
      | vert m =>
        rw [Set.disjoint_left]
        rintro z rfl h
        exact hcd (congrArg InitialCell.vert (H.injective_pos h))
      | edge i => exact hvertEdge k i
      | chord => exact hvertChord k
      | face l => exact hvertFace k l
    | edge i =>
      cases d with
      | aux n => exact absurd hd (aux_notMem_cells n)
      | vert m => exact (hvertEdge m i).symm
      | edge j => exact H.disjoint_cellSet_edge fun h => hcd (congrArg InitialCell.edge h)
      | chord => exact H.disjoint_cellSet_edge_chord i
      | face l => exact hedgeFace i l
    | chord =>
      cases d with
      | aux n => exact absurd hd (aux_notMem_cells n)
      | vert m => exact (hvertChord m).symm
      | edge j => exact (H.disjoint_cellSet_edge_chord j).symm
      | chord => exact absurd rfl hcd
      | face l => exact (hfaceChord l).symm
    | face k =>
      cases d with
      | aux n => exact absurd hd (aux_notMem_cells n)
      | vert m => exact (hvertFace m k).symm
      | edge j => exact (hedgeFace j k).symm
      | chord => exact hfaceChord k
      | face l =>
        cases k <;> cases l
        exacts [absurd rfl hcd, hdisj12, hdisj12.symm, absurd rfl hcd]
  · -- the open cells cover `C ∪ D`
    have hall : (⋃ c ∈ initialStructure.cells, H.realization.cell c)
        = ⋃ c : InitialCell, H.cellSet c := by
      refine Subset.antisymm (Set.iUnion₂_subset fun c _ => Set.subset_iUnion _ c)
        (Set.iUnion_subset fun c => ?_)
      match c with
      | .vert i => exact Set.subset_biUnion_of_mem (mem_cells_initialStructure_of_vert i)
      | .edge i => exact Set.subset_biUnion_of_mem (mem_cells_initialStructure_of_edge i)
      | .chord => exact Set.subset_biUnion_of_mem mem_cells_initialStructure_of_chord
      | .face k => exact Set.subset_biUnion_of_mem (mem_cells_initialStructure_of_face k)
      | .aux n => exact Set.empty_subset _
    rw [hall, H.iUnion_cellSet]
    refine Subset.antisymm (Set.union_subset (Set.union_subset Set.subset_union_left ?_) ?_) ?_
    · intro z hz
      rcases H.mem_cellSet_chord_or hz with h | rfl | rfl
      · exact Or.inr (by rw [hsplit]; exact Or.inr h)
      · exact Or.inl (H.pos_mem_outerArcs 1)
      · exact Or.inl (H.pos_mem_outerArcs 4)
    · rintro z (hz | hz)
      exacts [Or.inr (hface false hz), Or.inr (hface true hz)]
    · rintro z (hz | hz)
      · exact Or.inl (Or.inl hz)
      · rw [hsplit] at hz
        rcases hz with (hz | hz) | hz
        exacts [Or.inr (Or.inl hz), Or.inr (Or.inr hz),
          Or.inl (Or.inr (H.cellSet_chord_subset hz))]
  · -- every closed cell is the union of its open subcells
    rintro τ hτ
    have hidx : {c | c ∈ initialStructure.cells ∧ initialStructure.sub c τ}
        = {c | initSub c τ} := by
      ext c
      exact ⟨fun h => h.2, fun h => ⟨combInvariants_initialStructure.sub_mem_left h, h⟩⟩
    rw [hidx]
    cases τ with
    | aux n => exact absurd hτ (aux_notMem_cells n)
    | vert i =>
      have hset : {c | initSub c (.vert i)} = ({InitialCell.vert i} : Set InitialCell) := by
        ext c; exact initSub_iff_vert
      rw [hset, Set.biUnion_singleton]
      exact closure_singleton
    | edge i =>
      have hset : {c | initSub c (.edge i)}
          = ({InitialCell.edge i, .vert i, .vert (i + 1)} : Set InitialCell) := by
        ext c; exact initSub_iff_edge
      rw [hset]
      change closure (H.cellSet (.edge i)) = _
      rw [H.closure_cellSet_edge i]
      refine Subset.antisymm (fun z hz => ?_) ?_
      · rcases H.mem_cellSet_edge_or hz with h | rfl | rfl
        exacts [Set.mem_iUnion₂.2 ⟨_, Or.inl rfl, h⟩,
          Set.mem_iUnion₂.2 ⟨_, Or.inr (Or.inl rfl), rfl⟩,
          Set.mem_iUnion₂.2 ⟨_, Or.inr (Or.inr rfl), rfl⟩]
      · refine Set.iUnion₂_subset fun c hc => ?_
        rcases hc with rfl | rfl | rfl
        · exact H.cellSet_edge_subset i
        · rintro z rfl; exact H.pos_mem_outer i
        · rintro z rfl; exact H.pos_succ_mem_outer i
    | chord =>
      have hset : {c | initSub c .chord}
          = ({InitialCell.chord, .vert 1, .vert 4} : Set InitialCell) := by
        ext c; exact initSub_iff_chord
      rw [hset]
      change closure (H.cellSet .chord) = _
      rw [H.closure_cellSet_chord]
      refine Subset.antisymm (fun z hz => ?_) ?_
      · rcases H.mem_cellSet_chord_or hz with h | rfl | rfl
        exacts [Set.mem_iUnion₂.2 ⟨_, Or.inl rfl, h⟩,
          Set.mem_iUnion₂.2 ⟨_, Or.inr (Or.inl rfl), rfl⟩,
          Set.mem_iUnion₂.2 ⟨_, Or.inr (Or.inr rfl), rfl⟩]
      · refine Set.iUnion₂_subset fun c hc => ?_
        rcases hc with rfl | rfl | rfl
        · exact H.cellSet_chord_subset
        · rintro z rfl
          exact ⟨0, zero_mem_I, H.chord_zero⟩
        · rintro z rfl
          exact ⟨1, one_mem_I, H.chord_one⟩
    | face k =>
      have hset : {c | initSub c (.face k)} = insert (InitialCell.face k) (faceCells k) := by
        ext c; exact initSub_iff_face
      rw [hset, Set.biUnion_insert]
      change closure (H.cellSet (.face k))
        = H.cellSet (.face k) ∪ ⋃ x ∈ faceCells k, H.cellSet x
      rw [H.biUnion_faceCells k]
      exact hfaceCl k

/-- **The two 2-cells are open.** `IsCellDecomposition` does not record this, but
`IsCellDecomposition.face_eq` — assertion (viii) — takes it as a hypothesis, and
`thm:general-crosscut` hands it to the producer for free. Exported here so that no consumer has
to rederive it at stage 0. -/
theorem isOpen_cellSet_face (H : HexData)
    (hcross : IsCrosscut H.outerArcs H.chordSet (H.pos 1) (H.pos 4))
    (hcut : IsCutPair H.outerArcs (H.pos 1) (H.pos 4) (H.arcOf false) (H.arcOf true))
    (hcollars : HasArcCollars (inside H.outerArcs) H.chordSet) (k : Bool) :
    IsOpen (H.cellSet (.face k)) := by
  obtain ⟨-, -, -, -, hopen1, hopen2, -⟩ :=
    crosscut_cell_partition forall_isSeparating_of_isJordanCurve hcross hcut hcollars
  cases k
  exacts [hopen1, hopen2]

/-- **Assertion (vii) for the initial hexagonal cellulation.**  Each of its two faces was
defined as the inside of the curve obtained by joining one boundary arc to the crosscut; the
crosscut theorem says that curve is Jordan. -/
theorem isFaceJordan (H : HexData)
    (hcross : IsCrosscut H.outerArcs H.chordSet (H.pos 1) (H.pos 4))
    (hcut : IsCutPair H.outerArcs (H.pos 1) (H.pos 4) (H.arcOf false) (H.arcOf true)) :
    H.realization.IsFaceJordan where
  isJordanCurve := by
    intro F hF
    obtain ⟨k, rfl⟩ := hF
    cases k
    · change IsJordanCurve (frontier (H.cellSet (.face false)))
      rw [H.cellSet_face,
        (jordan_curve_theorem (hcross.isJordanCurve_union hcut)).frontier_inside]
      exact hcross.isJordanCurve_union hcut
    · change IsJordanCurve (frontier (H.cellSet (.face true)))
      rw [H.cellSet_face,
        (jordan_curve_theorem (hcross.isJordanCurve_union hcut.symm)).frontier_inside]
      exact hcross.isJordanCurve_union hcut.symm
  cell_eq_inside := by
    intro F hF
    obtain ⟨k, rfl⟩ := hF
    cases k
    · change inside (H.arcOf false ∪ H.chordSet) =
        inside (frontier (inside (H.arcOf false ∪ H.chordSet)))
      rw [(jordan_curve_theorem (hcross.isJordanCurve_union hcut)).frontier_inside]
    · change inside (H.arcOf true ∪ H.chordSet) =
        inside (frontier (inside (H.arcOf true ∪ H.chordSet)))
      rw [(jordan_curve_theorem (hcross.isJordanCurve_union hcut.symm)).frontier_inside]

/-- **`def:admissible-graph` minus the connectedness clause, for a realization of the initial
structure.** The 2-connectivity is `HexData.isTwoConnected_graph`; the outer cycle is the union
of the six outer arcs by construction; the one nonboundary edge is the crosscut, which is
polygonal and has its interior in the open domain because it is a crosscut.

`rem:intermediate-disconnection` waives connectedness of the open nonboundary part at
intermediate stages only. The initial pair does satisfy it — `HexData.isConnected_nonboundary` —
and `InitialData.generatedPair_isAdmissible` records the strong form. -/
theorem isWeaklyAdmissible (H : HexData)
    (hcross : IsCrosscut H.outerArcs H.chordSet (H.pos 1) (H.pos 4)) :
    H.realization.IsWeaklyAdmissible H.outerArcs (H.outerArcs ∪ inside H.outerArcs) where
  isTwoConnected := H.isTwoConnected_graph
  outerSet_eq := H.outerSet_realization
  isPolygonal := by
    rintro e he hne
    -- the only nonboundary 1-cell is the crosscut
    rcases (he : e ∈ InitialCell.edges) with ⟨i, rfl⟩ | rfl
    · exact absurd (Set.mem_range_self i) hne
    · exact hcross.polygonal
  cell_subset := by
    rintro e he hne
    rcases (he : e ∈ InitialCell.edges) with ⟨i, rfl⟩ | rfl
    · exact absurd (Set.mem_range_self i) hne
    · intro z hz
      exact ⟨Or.inr (hcross.sdiff_subset hz), (hcross.sdiff_subset hz).1⟩
  skeletonSet_subset := by
    rw [H.skeletonSet_realization]
    refine Set.union_subset Set.subset_union_left fun z hz => ?_
    rcases H.mem_cellSet_chord_or hz with h | rfl | rfl
    · exact Or.inr (hcross.sdiff_subset h)
    · exact Or.inl (H.pos_mem_outerArcs 1)
    · exact Or.inl (H.pos_mem_outerArcs 4)

end HexData

/-! ### The closed square, as a domain

`GeneratedPair` asks for the *closed* target domain. `Schoenflies.inside_modelCurve` identifies
the Jordan domain of `S` with the open square, so the closed domain `S ∪ Int(S)` is literally
`Q = [-1,1]²`. -/

/-- **`S ∪ Int(S) = Q`.** -/
theorem modelCurve_union_inside : modelCurve ∪ inside modelCurve = Plane.closedSquare 0 1 := by
  rw [inside_modelCurve]
  ext x
  rw [Set.mem_union, mem_openSquare_zero_one, mem_closedSquare_zero_one]
  constructor
  · rintro (h | h)
    · exact le_of_eq (h : Plane.supNorm x = 1)
    · exact h.le
  · intro h
    rcases lt_or_eq_of_le h with h' | h'
    · exact Or.inr h'
    · exact Or.inl h'

/-! ### The initial pair is a `GeneratedPair`

Both realizations are instances of the two `HexData` theorems above; all that is left is to
present the hypotheses in the shape they take, which on the source side means rewriting
`d.src.outerArcs` to `C` and on the target side `d.tgt.outerArcs` to `S`. -/

namespace InitialData

variable {C : Set Plane} (d : InitialData C)

/-- The crosscut configuration on the source side, with the outer cycle named as the `HexData`
sees it. -/
theorem isCrosscut_src : IsCrosscut d.src.outerArcs d.src.chordSet (d.src.pos 1) (d.src.pos 4) := by
  rw [d.src_outerArcs]; exact d.isCrosscut

/-- The crosscut configuration on the target side. -/
theorem isCrosscut_tgt : IsCrosscut d.tgt.outerArcs d.tgt.chordSet (d.tgt.pos 1) (d.tgt.pos 4) := by
  rw [d.tgt_outerArcs]; exact d.isCrosscutTarget

/-- **Assertion (i) on the source side**: the fifteen open cells of `Γ` decompose `C ∪ D`. -/
theorem src_isCellDecomposition : d.sourceRealization.IsCellDecomposition (C ∪ inside C) := by
  have h := d.src.isCellDecomposition d.isCrosscut_src
    (by rw [d.src_outerArcs]; exact d.isCutPair)
    (by rw [d.src_outerArcs]; exact d.hasArcCollarsSource)
  rwa [d.src_outerArcs] at h

/-- **Assertion (i) on the target side**: the fifteen open cells of `Γ'` decompose `Q`. -/
theorem tgt_isCellDecomposition :
    d.targetRealization.IsCellDecomposition (Plane.closedSquare 0 1) := by
  have h := d.tgt.isCellDecomposition d.isCrosscut_tgt
    (by rw [d.tgt_outerArcs]; exact d.isCutPairTarget)
    (by rw [d.tgt_outerArcs]; exact d.hasArcCollarsTarget)
  rwa [d.tgt_outerArcs, modelCurve_union_inside] at h

/-- **`def:admissible-graph` (weak form) on the source side.** -/
theorem src_isWeaklyAdmissible : d.sourceRealization.IsWeaklyAdmissible C (C ∪ inside C) := by
  have h := d.src.isWeaklyAdmissible d.isCrosscut_src
  rwa [d.src_outerArcs] at h

/-- **`def:admissible-graph` (weak form) on the target side.** -/
theorem tgt_isWeaklyAdmissible :
    d.targetRealization.IsWeaklyAdmissible modelCurve (Plane.closedSquare 0 1) := by
  have h := d.tgt.isWeaklyAdmissible d.isCrosscut_tgt
  rwa [d.tgt_outerArcs, modelCurve_union_inside] at h

/-- **The two source 2-cells are open** — the hypothesis
`IsCellDecomposition.face_eq` takes and `IsCellDecomposition` does not record. -/
theorem isOpen_sourceRealization_cell_face (k : Bool) :
    IsOpen (d.sourceRealization.cell (.face k)) :=
  d.src.isOpen_cellSet_face d.isCrosscut_src (by rw [d.src_outerArcs]; exact d.isCutPair)
    (by rw [d.src_outerArcs]; exact d.hasArcCollarsSource) k

/-- **The two target 2-cells are open.** -/
theorem isOpen_targetRealization_cell_face (k : Bool) :
    IsOpen (d.targetRealization.cell (.face k)) :=
  d.tgt.isOpen_cellSet_face d.isCrosscut_tgt (by rw [d.tgt_outerArcs]; exact d.isCutPairTarget)
    (by rw [d.tgt_outerArcs]; exact d.hasArcCollarsTarget) k

/-- **Stage 0 of the Schönflies recursion.** The initial matched pair of `prop:initial-pair` is a
generated matched cellulation: it is generated from `Schoenflies.initialStructure` by the empty
sequence of elementary operations (`GeneratedStructure.base`), its two realizations are the two
realizations of `prop:initial-pair`, and the two cell decompositions are
`lem:cellulation-invariants`(i) on each side.

This is the base case of the whole construction: `thm:finite-transfer` consumes a `GeneratedPair`
and produces one, and this is the first. -/
noncomputable def generatedPair :
    GeneratedPair initialStructure C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1) where
  str := initialStructure
  generated := GeneratedStructure.base
  str_combInvariants := combInvariants_initialStructure
  str_boundaryCycles := boundaryCycles_initialStructure
  src := d.sourceRealization
  tgt := d.targetRealization
  homeo := d.skeletonHomeo
  src_isCellDecomposition := d.src_isCellDecomposition
  tgt_isCellDecomposition := d.tgt_isCellDecomposition
  src_isFaceJordan := d.src.isFaceJordan d.isCrosscut_src
    (by rw [d.src_outerArcs]; exact d.isCutPair)
  tgt_isFaceJordan := d.tgt.isFaceJordan d.isCrosscut_tgt
    (by rw [d.tgt_outerArcs]; exact d.isCutPairTarget)
  tgtInterior_isOpen := by
    rw [closedSquare_sdiff_modelCurve]
    exact Plane.isOpen_openSquare 0 1
  tgtInterior_frontier_subset := by
    rw [closedSquare_sdiff_modelCurve]
    refine (Plane.frontier_openSquare_subset 0 1).trans ?_
    rw [← modelCurve_eq_frontier, ← d.tgt_isWeaklyAdmissible.outerSet_eq]
    exact d.targetRealization.outerSet_subset_skeletonSet
  tgt_isPolygonal := by
    intro e he
    change e ∈ E(initSkel) at he
    change IsPolygonal (Graph.edgeArc d.tgt.draw e)
    exact d.isPolygonal_tgt_edgeArc he
  src_isWeaklyAdmissible := d.src_isWeaklyAdmissible
  tgt_isWeaklyAdmissible := d.tgt_isWeaklyAdmissible

@[simp] theorem generatedPair_str : d.generatedPair.str = initialStructure := rfl

@[simp] theorem generatedPair_src : d.generatedPair.src = d.sourceRealization := rfl

@[simp] theorem generatedPair_tgt : d.generatedPair.tgt = d.targetRealization := rfl

@[simp] theorem generatedPair_homeo : d.generatedPair.homeo = d.skeletonHomeo := rfl

/-- The combinatorial invariants at stage 0, read off the bundle: this is what
`GeneratedPair.combInvariants` needs supplied at the base, and what every later stage inherits. -/
theorem generatedPair_combInvariants : d.generatedPair.str.CombInvariants :=
  d.generatedPair.combInvariants combInvariants_initialStructure

/-- **The initial pair is admissible in the strong sense**, on both sides.
`rem:intermediate-disconnection` waives connectedness of the open nonboundary part at
intermediate stages; at stage 0 it holds, the open nonboundary part being the open crosscut. -/
theorem generatedPair_src_isAdmissible :
    d.generatedPair.src.IsAdmissible C (C ∪ inside C) :=
  d.generatedPair.src_isAdmissible d.isConnected_sourceRealization_nonboundary

theorem generatedPair_tgt_isAdmissible :
    d.generatedPair.tgt.IsAdmissible modelCurve (Plane.closedSquare 0 1) :=
  d.generatedPair.tgt_isAdmissible d.isConnected_sourceRealization_nonboundary

end InitialData

/-- **Stage 0 from the anchored initial pair.** `AnchoredInitialData` adds only the clause
`a, b ∈ 𝒜`, which no field of `GeneratedPair` mentions; it is what lets a later stage run a fresh
crosscut into `a` or `b` (`AnchoredInitialData.stronglyAccessible_a`). So the pair is built from
the underlying `InitialData`, and this is the specialisation for a consumer holding the anchored
form. -/
noncomputable def AnchoredInitialData.generatedPair {C : Set Plane} {A : AnchorSet C}
    (D : AnchoredInitialData C A) :
    GeneratedPair initialStructure C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1) :=
  D.toInitialData.generatedPair

/-! ### The base case meets the recursion

`Schoenflies.finite_transfer_toward_square` and `Schoenflies.EarStep` carry `[Infinite γ]`, and
`FiniteTransfer.lean` argues that without it `EarStep` is *false*: an ear insertion consumes
fresh cell names for the ear's interior vertices, its edges and the two 2-cells the split
creates, so a naming type that the current stage has exhausted refutes it.

The initial structure names fifteen cells. `InitialCell` therefore carries a fifth constructor,
`InitialCell.aux : ℕ → InitialCell`, which is the spare supply and nothing else: no `aux` name is
a cell, every `aux` name has empty open cell, and `initSub` relates none of them — the reflexive
clause of `≼_abs` is restricted to `Schoenflies.cellNames` precisely so that
`CombInvariants.sub_mem_left` and `.sub_mem_right`, which say that `≼_abs` relates cells to
cells, stay true.

The alternative was a relabelling of a `CellStructure` and both of its realizations along an
injection `InitialCell ↪ γ` into an infinite naming type. That is several hundred lines and buys
nothing the spare constructor does not, since the base of `GeneratedStructure` is a parameter and
stage 0 uses only the `base` constructor — no inductive derivation has to be transported. -/

instance : Infinite InitialCell :=
  Infinite.of_injective InitialCell.aux fun _ _ h => by injection h

/-- **The naming type of the initial structure is infinite**, so the base case really can be fed
to `thm:finite-transfer`, whose `[Infinite γ]` is not decoration: an ear insertion consumes fresh
cell names, and on a finite naming type `Schoenflies.EarStep` is false. The supply is
`InitialCell.aux`, and no `aux` name is a cell of `initialStructure`. -/
theorem infinite_initialCell : Infinite InitialCell := inferInstance

/-! ### The interface, exercised

A machine-checked statement that stage 0 delivers exactly what `thm:finite-transfer` reads off a
`GeneratedPair`: the abstract structure carries the combinatorial invariants, the source and
target realizations are cell decompositions of the two closed domains, and both are admissible in
the strong sense. Nothing below mentions how the pair was built. -/
example {C : Set Plane} (hC : IsJordanCurve C) :
    ∃ P : GeneratedPair initialStructure C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1),
      P.str.CombInvariants ∧ P.src.IsAdmissible C (C ∪ inside C) ∧
        P.tgt.IsAdmissible modelCurve (Plane.closedSquare 0 1) :=
  ⟨(initialData hC).generatedPair, (initialData hC).generatedPair_combInvariants,
    (initialData hC).generatedPair_src_isAdmissible,
    (initialData hC).generatedPair_tgt_isAdmissible⟩

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/InitialGenerated.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/InteriorHomeomorphism.lean ======
section


/-!
# The interior homeomorphism

This module starts the quantitative recursion at the canonical initial matched pair.  It closes
the construction of the nested stage sequence and therefore obtains the limit homeomorphism
between the inside of an arbitrary Jordan curve and the open square.
-/

open Set

namespace Schoenflies

variable {C : Set Plane}

/-- The initial-pair interface and the endgame interface express the same restricted
homeomorphism data with fields in a different order. -/
theorem IsHomeoOn.toIsSetHomeoOn {u v : Plane → Plane} {X Y : Set Plane}
    (h : IsHomeoOn u v X Y) : IsSetHomeoOn u v X Y where
  continuousOn := h.continuousOn
  continuousOn_inv := h.continuousOn_inv
  mapsTo := h.mapsTo
  mapsTo_inv := h.mapsTo_inv
  leftInvOn := h.invOn.1
  rightInvOn := h.invOn.2

/-- The anchored initial pair using the boundary homeomorphism supplied by the caller. -/
noncomputable def prescribedAnchoredInitialData (hC : IsJordanCurve C)
    (u v : Plane → Plane) (hu : IsHomeoOn u v C modelCurve) :
    AnchoredInitialData C (anchorSet hC) :=
  (exists_anchoredInitialData_of_homeo hC (anchorSet hC) u v
    hu.toIsSetHomeoOn).choose

theorem prescribedAnchoredInitialData_u (hC : IsJordanCurve C)
    (u v : Plane → Plane) (hu : IsHomeoOn u v C modelCurve) :
    (prescribedAnchoredInitialData hC u v hu).toInitialData.u = u :=
  (exists_anchoredInitialData_of_homeo hC (anchorSet hC) u v
    hu.toIsSetHomeoOn).choose_spec.1

/-- The quantitative sequence starting with a prescribed boundary homeomorphism. -/
noncomputable def prescribedJordanStageSequence (hC : IsJordanCurve C)
    (u v : Plane → Plane) (hu : IsHomeoOn u v C modelCurve) :
    StageSequence InitialCell initialStructure C :=
  denseQuantitativeStageSequence
    (prescribedAnchoredInitialData hC u v hu).generatedPair
    (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
      combInvariants_initialStructure

/-- The canonical, fully quantitative sequence of matched subdivisions associated with a
Jordan curve. -/
noncomputable def jordanStageSequence (hC : IsJordanCurve C) :
    StageSequence InitialCell initialStructure C :=
  denseQuantitativeStageSequence (initialData hC).generatedPair
    (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
      combInvariants_initialStructure

/-- **`prop:interior-homeomorphism`.** Every Jordan curve bounds a domain homeomorphic to the
open square. -/
theorem exists_isHomeoOn_inside_openSquare (hC : IsJordanCurve C) :
    ∃ F G : Plane → Plane,
      IsHomeoOn F G (inside C) (Plane.openSquare 0 1) := by
  let T := jordanStageSequence hC
  exact ⟨T.limitTower.F, T.limitTower.inv, T.isHomeoOn_F⟩

/-- The selected limit map on the open Jordan domain. -/
noncomputable def jordanInteriorMap (hC : IsJordanCurve C) : Plane → Plane :=
  (jordanStageSequence hC).limitTower.F

/-- The selected inverse limit map on the open square. -/
noncomputable def jordanInteriorInv (hC : IsJordanCurve C) : Plane → Plane :=
  (jordanStageSequence hC).limitTower.inv

theorem jordanInteriorMap_isHomeoOn (hC : IsJordanCurve C) :
    IsHomeoOn (jordanInteriorMap hC) (jordanInteriorInv hC)
      (inside C) (Plane.openSquare 0 1) :=
  (jordanStageSequence hC).isHomeoOn_F

/-- The limit map already agrees with the prescribed initial boundary homeomorphism wherever
the latter is evaluated on the Jordan curve. `Schoenflies/BoundaryAnchors.lean` supplies the
additional data used to prove boundary continuity. -/
theorem jordanInteriorMap_eq_initialData_u (hC : IsJordanCurve C) :
    EqOn (jordanInteriorMap hC) (initialData hC).u C := by
  intro x hx
  let T := jordanStageSequence hC
  have hxskel : x ∈ (T.stage 0).src.skeletonSet := by
    change x ∈ (initialData hC).sourceRealization.skeletonSet
    rw [(initialData hC).sourceRealization_skeletonSet]
    exact Or.inl hx
  calc
    jordanInteriorMap hC x = (T.stage 0).homeo.toFun x :=
      T.F_eq_skelHomeo hxskel (Or.inl hx)
    _ = (initialData hC).skeletonHomeo.toFun x := by rfl
    _ = (initialData hC).u x := (initialData hC).skeletonHomeo_eq_u hx

/-- The limit map selected from the prescribed initial pair agrees pointwise with the caller's
boundary homeomorphism. -/
theorem prescribedJordanStageSequence_F_eq_boundary (hC : IsJordanCurve C)
    (u v : Plane → Plane) (hu : IsHomeoOn u v C modelCurve) :
    EqOn (prescribedJordanStageSequence hC u v hu).limitTower.F u C := by
  intro x hx
  let D := prescribedAnchoredInitialData hC u v hu
  let T := prescribedJordanStageSequence hC u v hu
  have hxskel : x ∈ (T.stage 0).src.skeletonSet := by
    change x ∈ D.toInitialData.sourceRealization.skeletonSet
    rw [D.toInitialData.sourceRealization_skeletonSet]
    exact Or.inl hx
  calc
    T.limitTower.F x = (T.stage 0).homeo.toFun x :=
      T.F_eq_skelHomeo hxskel (Or.inl hx)
    _ = D.toInitialData.skeletonHomeo.toFun x := by rfl
    _ = D.toInitialData.u x := D.toInitialData.skeletonHomeo_eq_u hx
    _ = u x := by rw [prescribedAnchoredInitialData_u hC u v hu]

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/InteriorHomeomorphism.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/BoundaryAnchors.lean ======
section


/-!
# Boundary anchors retained by the quantitative recursion

Every reverse quantitative stage selects a finite metric net of accessible points on the model
curve.  This module takes their countable union, proves it dense, transports it through the
prescribed boundary homeomorphism, and records the finite-stage witness for every transported
source anchor.

## Blueprint

This discharges `lem:anchor-density` and constructs the `HasAnchorCrosscuts` and `HasSpokes`
inputs used in `prop:boundary-continuity`.
-/

open Filter Metric Set
open scoped Graph

namespace Schoenflies

variable {γ : Type*} {S₀ : CellStructure γ} {C : Set Plane}

/-- An admissible realization of the closed Jordan domain is exactly a finite stage in the
form consumed by the skeleton-crosscut theorem. -/
theorem CellStructure.Realization.IsAdmissible.isStageOn
    {S : CellStructure γ} {R : S.Realization}
    (h : R.IsAdmissible C (C ∪ inside C)) :
    Graph.IsStageOn R.graph R.drawing C (inside C) where
  isDrawing := R.isDrawing
  polygonal := by
    intro e he hnonboundary
    have heSkel : e ∈ E(S.skel) := by rwa [R.edgeSet_graph] at he
    apply h.isPolygonal heSkel
    intro heOuter
    apply hnonboundary
    have heOuterMap : e ∈ E(S.outerGraph.map R.pos) := by
      rw [Graph.edgeSet_map]
      exact heOuter
    rw [← h.outerSet_eq]
    exact Graph.edgeArc_subset_pointSet heOuterMap
  disjoint := Set.disjoint_left.2 fun x hxC hxInside => inside_subset_compl hxInside hxC
  vertex_mem := by
    intro x hxV hxC
    have hxDom : x ∈ C ∪ inside C := h.skeletonSet_subset
      (Graph.vertexSet_subset_pointSet hxV)
    exact hxDom.resolve_left hxC
  edge_split := by
    intro e x y hlink
    have heSkel : e ∈ E(S.skel) := by
      rw [← R.edgeSet_graph]
      exact hlink.edge_mem
    by_cases heOuter : e ∈ E(S.outerGraph)
    · have heOuterMap : e ∈ E(S.outerGraph.map R.pos) := by
        rw [Graph.edgeSet_map]
        exact heOuter
      rw [← h.outerSet_eq]
      exact Or.inl (Graph.edgeArc_subset_pointSet heOuterMap)
    · right
      obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet heSkel
      have hcell := h.cell_subset heSkel heOuter
      rw [R.cell_edge hab, union_inside_sdiff] at hcell
      rcases hlink.eq_and_eq_or_eq_and_eq (hab.map R.pos) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcell
      · simpa only [Set.pair_comm] using hcell
  isConnected_diff := by
    rw [← h.outerSet_eq]
    exact h.isConnected_nonboundary

/-- A vertex approached by points of the graph off `C` is incident with an edge not contained
in `C`.  A sufficiently small vertex square excludes every other vertex and every nonincident
edge. -/
theorem Graph.IsDrawing.exists_nonboundary_incident_of_mem_closure
    {G : Graph Plane γ} {drawing : γ → ℝ → Plane} [G.Finite]
    (h : G.IsDrawing drawing) {c : Plane} (hcV : c ∈ V(G)) (hcC : c ∈ C)
  (hclosure : c ∈ closure (Graph.pointSet G drawing \ C)) :
    ∃ e, G.Inc e c ∧ Graph.Nonboundary drawing C e := by
  obtain ⟨r, hr, hvert, hedge⟩ := h.exists_square_at hcV
  obtain ⟨z, hzOpen, hzGraph, hzC⟩ := mem_closure_iff.1 hclosure
    (Plane.openSquare c r) (Plane.isOpen_openSquare c r) (Plane.mem_openSquare_self hr)
  have hzClosed : z ∈ Plane.closedSquare c r :=
    Plane.openSquare_subset_closedSquare c r hzOpen
  rcases hzGraph with hzV | hzE
  · have hzc : z = c := by
      by_contra hne
      exact hvert z hzV hne hzClosed
    exact absurd hcC (hzc ▸ hzC)
  · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hzE
    have hinc : G.Inc e c := by
      by_contra hninc
      exact Set.disjoint_left.1 (hedge e he hninc) hzClosed hze
    exact ⟨e, hinc, fun hsub => hzC (hsub hze)⟩

/-- The set-level interior part of a finite stage is the point set of the trace subgraph whose
support is the open region. -/
theorem Graph.pointSet_traceGraph_eq_interiorPart
    {G : Graph Plane γ} {drawing : γ → ℝ → Plane}
    (h : G.IsDrawing drawing) (D : Set Plane) :
    Graph.pointSet (Graph.traceGraph G drawing D) drawing =
      Graph.interiorPart G drawing D := by
  apply Set.Subset.antisymm
  · rintro z (hzV | hzE)
    · exact Or.inl hzV
    · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hzE
      obtain ⟨x, y, hxy⟩ :=
        (Graph.traceGraph G drawing D).exists_isLink_of_mem_edgeSet he
      have ht := (Graph.traceGraph_isLink D).1 hxy
      exact Or.inr (Set.mem_iUnion₂.2 ⟨e, ⟨ht.2.1.edge_mem, ht.1⟩, hze⟩)
  · rintro z (hzV | hzE)
    · exact Or.inl hzV
    · obtain ⟨e, ⟨he, heD⟩, hze⟩ := Set.mem_iUnion₂.1 hzE
      obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
      have harc := h.edge_isArcBetween hxy
      apply Or.inr
      exact Set.mem_iUnion₂.2 ⟨e, by
        rw [Graph.edgeSet_eq_setOfPred_exists_isLink]
        exact ⟨x, y, (Graph.traceGraph_isLink D).2
          ⟨heD, hxy, heD harc.left_mem, heD harc.right_mem⟩⟩, hze⟩

/-- A nonempty walk is polygonal when the edge arcs actually used by that walk are polygonal;
no condition on unused (and possibly wild outer) edges is needed. -/
theorem Graph.IsDrawing.isPolygonal_edgesCover_of_mem
    {G : Graph Plane γ} {drawing : γ → ℝ → Plane}
    (h : G.IsDrawing drawing) {a b : Plane} {W : List γ}
    (hW : G.IsWalk a W b) (hne : W ≠ [])
    (hpoly : ∀ e ∈ W, IsPolygonal (Graph.edgeArc drawing e)) :
    IsPolygonal (Graph.edgesCover drawing W) := by
  induction hW with
  | nil => exact absurd rfl hne
  | @cons a c b e W hlink hW ih =>
      rcases eq_or_ne W [] with rfl | hWne
      · simpa using hpoly e (List.mem_cons_self ..)
      · rw [Graph.edgesCover_cons]
        exact (hpoly e (List.mem_cons_self ..)).union
          (ih hWne fun f hf => hpoly f (List.mem_cons_of_mem e hf))
          ⟨c, (h.edge_isArcBetween hlink).right_mem,
            hW.left_mem_edgesCover h hWne⟩

/-- A walk in an injectively mapped graph lifts to a walk in the original graph, starting at
the prescribed preimage vertex. -/
theorem Graph.IsWalk.exists_lift_map
    {α α' β : Type*} {G : Graph α β} {f : α → α'}
    (hf : Set.InjOn f V(G)) {u : α} (hu : u ∈ V(G))
    {W : List β} {y : α'} (h : (G.map f).IsWalk (f u) W y) :
    ∃ v : α, G.IsWalk u W v ∧ f v = y := by
  induction W generalizing u y with
  | nil =>
      have hy : f u = y := h.eq_of_nil
      exact ⟨u, Graph.IsWalk.nil hu, hy⟩
  | cons e W ih =>
      cases h with
      | @cons _ w _ _ _ hlink htail =>
          obtain ⟨u₀, w₀, hlink₀, hu₀, hw₀⟩ := hlink
          have huu₀ : u₀ = u := hf hlink₀.left_mem hu hu₀
          subst u₀
          subst w
          obtain ⟨v, hv, hfv⟩ := ih hlink₀.right_mem htail
          exact ⟨v, Graph.IsWalk.cons hlink₀ hv, hfv⟩

/-- The corresponding lifting statement for a simple path. -/
theorem Graph.IsPath.exists_lift_map
    {α α' β : Type*} {G : Graph α β} {f : α → α'}
    (hf : Set.InjOn f V(G)) {u : α} (hu : u ∈ V(G))
    {W : List β} {y : α'} (h : (G.map f).IsPath (f u) W y) :
    ∃ v : α, G.IsPath u W v ∧ f v = y := by
  induction W generalizing u y with
  | nil =>
      have hy : f u = y := h.isWalk.eq_of_nil
      exact ⟨u, Graph.IsPath.nil hu, hy⟩
  | cons e W ih =>
      cases h with
      | @cons _ w _ _ _ hlink htail hfresh =>
          obtain ⟨u₀, w₀, hlink₀, hu₀, hw₀⟩ := hlink
          have huu₀ : u₀ = u := hf hlink₀.left_mem hu hu₀
          subst u₀
          subst w
          obtain ⟨v, hv, hfv⟩ := ih hlink₀.right_mem htail
          refine ⟨v, Graph.IsPath.cons hlink₀ hv ?_, hfv⟩
          intro huTail
          apply hfresh
          rw [Graph.walkVertices_map]
          exact ⟨u, huTail, rfl⟩

/-- A skeleton homeomorphism carries the union of any finite list of corresponding edges onto
the union of the same edge list in the target realization. -/
theorem CellStructure.SkeletonHomeo.image_edgesCover
    {S : CellStructure γ} {R₁ R₂ : S.Realization}
    (g : CellStructure.SkeletonHomeo R₁ R₂) {W : List γ}
    (hW : ∀ e ∈ W, e ∈ E(S.skel)) :
    g.toFun '' Graph.edgesCover R₁.drawing W = Graph.edgesCover R₂.drawing W := by
  induction W with
  | nil => simp
  | cons e W ih =>
      rw [Graph.edgesCover_cons, Graph.edgesCover_cons, Set.image_union,
        g.edgeArc_image (hW e (List.mem_cons_self ..)),
        ih (fun f hf => hW f (List.mem_cons_of_mem e hf))]

/-- Strengthened skeleton-crosscut extraction: the crosscut is the carrier of a simple graph
path all of whose edges are nonboundary.  This edge-list form can be transported to a matched
realization edge by edge. -/
theorem Graph.IsStageOn.exists_crosscut_path
    {G : Graph Plane γ} {drawing : γ → ℝ → Plane} [G.Finite]
    (h : G.IsStageOn drawing C (inside C)) (hC : IsJordanCurve C)
    {a b : Plane} (hab : a ≠ b) (haC : a ∈ C) (hbC : b ∈ C)
    (ha : ∃ e, G.Inc e a ∧ Graph.Nonboundary drawing C e)
    (hb : ∃ e, G.Inc e b ∧ Graph.Nonboundary drawing C e) :
    ∃ W : List γ, G.IsPath a W b ∧
      (∀ e ∈ W, Graph.Nonboundary drawing C e) ∧
      IsCrosscut C (Graph.edgesCover drawing W) a b := by
  classical
  by_cases hbig : ∃ (e : γ) (x y : Plane),
      G.IsLink e x y ∧ Graph.Nonboundary drawing C e ∧ x ∈ C ∧ y ∈ C
  · obtain ⟨e, x, y, hlink, hnonboundary, hxC, hyC⟩ := hbig
    have hlab : G.IsLink e a b :=
      h.isLink_of_ends_mem hlink hnonboundary hxC hyC hab ha hb
    have hpath : G.IsPath a [e] b := Graph.IsPath.single hlab hab
    have hpoly : IsPolygonal (Graph.edgesCover drawing [e]) := by
      rw [Graph.edgesCover_cons, Graph.edgesCover_nil, union_empty]
      exact h.polygonal hlab.edge_mem hnonboundary
    have hinter : Graph.edgesCover drawing [e] \ {a, b} ⊆ inside C := by
      rw [Graph.edgesCover_cons, Graph.edgesCover_nil, union_empty]
      rcases h.edge_split hlab with houter | hinter
      · exact absurd houter hnonboundary
      · exact hinter
    exact ⟨[e], hpath, fun f hf => by
        have hfe : f = e := by simpa using hf
        subst f
        exact hnonboundary,
      ⟨hC, h.isDrawing.path_isArcBetween hpath (by simp), hpoly,
        haC, hbC, hinter⟩⟩
  · have hcase : ∀ ⦃e : γ⦄ ⦃x y : Plane⦄, G.IsLink e x y →
        Graph.Nonboundary drawing C e → x ∈ C → y ∉ C :=
      fun e x y hlink hnonboundary hxC hyC =>
        hbig ⟨e, x, y, hlink, hnonboundary, hxC, hyC⟩
    obtain ⟨ea, ⟨ya, hla⟩, hanb⟩ := ha
    obtain ⟨eb, ⟨yb, hlb⟩, hbnb⟩ := hb
    have hyaD : ya ∈ inside C :=
      h.vertex_mem hla.right_mem (hcase hla hanb haC)
    have hybD : yb ∈ inside C :=
      h.vertex_mem hlb.right_mem (hcase hlb hbnb hbC)
    let K := Graph.traceGraph G drawing (inside C)
    have hKle : K ≤ G := Graph.traceGraph_le _
    have : K.Finite := Graph.Finite.of_le hKle
    have hKpoint : Graph.pointSet K drawing =
        Graph.interiorPart G drawing (inside C) :=
      Graph.pointSet_traceGraph_eq_interiorPart h.isDrawing (inside C)
    have hyaK : ya ∈ V(K) := by
      rw [Graph.traceGraph_vertexSet]
      exact ⟨hla.right_mem, hyaD⟩
    have hybK : yb ∈ V(K) := by
      rw [Graph.traceGraph_vertexSet]
      exact ⟨hlb.right_mem, hybD⟩
    have hKconn : K.Connected := Graph.connected_of_isPreconnected_pointSet
      (h.isDrawing.mono hKle)
      (hKpoint.symm ▸ h.isPreconnected_interiorPart hcase) ⟨ya, hyaK⟩
    obtain ⟨W, hWK⟩ := hKconn.exists_isPath hyaK hybK
    have hWG : G.IsPath ya W yb := hWK.mono hKle
    have hybne : yb ≠ b := fun heq =>
      h.notMem_of_mem_curve hbC (heq ▸ hybD)
    have hlast : G.IsPath yb [eb] b := Graph.IsPath.single hlb.symm hybne
    have htail : G.IsPath ya (W ++ [eb]) b := by
      apply hWG.append hlast
      intro y hyW hyLast
      have hyK : y ∈ V(K) := by
        rw [Graph.walkVertices_congr_of_le hKle
          (fun e he => hWK.edge_mem he)] at hyW
        exact Graph.walkVertices_subset_vertexSet hWK.left_mem hyW
      have hyD : y ∈ inside C := by
        rw [Graph.traceGraph_vertexSet] at hyK
        exact hyK.2
      rcases Graph.mem_walkVertices_iff.1 hyLast with rfl | hyCovered
      · rfl
      · obtain ⟨e, he, hinc⟩ := hyCovered
        have heq : e = eb := by simpa using he
        subst e
        rcases hinc.eq_or_eq_of_isLink hlb with rfl | rfl
        · exact absurd hbC (h.notMem_curve hyD)
        · rfl
    have hafresh : a ∉ G.walkVertices ya (W ++ [eb]) := by
      intro haTail
      rcases Graph.mem_walkVertices_iff.1 haTail with haya | haCovered
      · exact h.notMem_of_mem_curve haC (haya ▸ hyaD)
      · rw [Graph.coveredVertices_append] at haCovered
        rcases haCovered with haW | haeb
        · have haK : a ∈ V(K) := by
            have hcoverEq : G.coveredVertices W = K.coveredVertices W :=
              Graph.coveredVertices_congr_of_le hKle (fun e he => hWK.edge_mem he)
            exact Graph.coveredVertices_subset_vertexSet (hcoverEq ▸ haW)
          rw [Graph.traceGraph_vertexSet] at haK
          exact h.notMem_of_mem_curve haC haK.2
        · obtain ⟨e, he, hinc⟩ := haeb
          have heq : e = eb := by simpa using he
          subst e
          rcases hinc.eq_or_eq_of_isLink hlb with heq | heq
          · exact hab heq
          · exact h.notMem_of_mem_curve haC (heq ▸ hybD)
    let Wfull := ea :: (W ++ [eb])
    have hfull : G.IsPath a Wfull b := Graph.IsPath.cons hla htail hafresh
    have hfullne : Wfull ≠ [] := List.cons_ne_nil _ _
    have hWnonboundary : ∀ e ∈ Wfull, Graph.Nonboundary drawing C e := by
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hanb
      rcases List.mem_append.1 he with heW | heLast
      · have heK := hWK.edge_mem heW
        obtain ⟨x, y, hxyK⟩ := K.exists_isLink_of_mem_edgeSet heK
        have ht := (Graph.traceGraph_isLink (inside C)).1 hxyK
        intro houter
        have hxArc := (h.isDrawing.edge_isArcBetween ht.2.1).left_mem
        exact h.notMem_of_mem_curve (houter hxArc) (ht.1 hxArc)
      · have heq : e = eb := by simpa using heLast
        exact heq ▸ hbnb
    have hpoly : IsPolygonal (Graph.edgesCover drawing Wfull) :=
      Graph.IsDrawing.isPolygonal_edgesCover_of_mem h.isDrawing hfull.isWalk hfullne
        (fun e he => h.polygonal (hfull.edge_mem he) (hWnonboundary e he))
    have hinter : Graph.edgesCover drawing Wfull \ {a, b} ⊆ inside C := by
      rintro z ⟨hzCover, hzab⟩
      apply h.pointSet_diff_subset
      refine ⟨Graph.edgesCover_subset_pointSet
        (fun e he => hfull.edge_mem he) hzCover, fun hzC => ?_⟩
      obtain ⟨e, he, hze⟩ := Graph.mem_edgesCover_iff.1 hzCover
      rcases List.mem_cons.1 he with rfl | he
      · rcases h.edgeArc_inter_curve hla hanb ⟨hze, hzC⟩ with rfl | rfl
        · exact hzab (Or.inl rfl)
        · exact h.notMem_of_mem_curve hzC hyaD
      · rcases List.mem_append.1 he with heW | heLast
        · have heK := hWK.edge_mem heW
          obtain ⟨x, y, hxyK⟩ := K.exists_isLink_of_mem_edgeSet heK
          have ht := (Graph.traceGraph_isLink (inside C)).1 hxyK
          exact h.notMem_of_mem_curve hzC (ht.1 hze)
        · have heq : e = eb := by simpa using heLast
          subst e
          rcases h.edgeArc_inter_curve hlb hbnb ⟨hze, hzC⟩ with rfl | rfl
          · exact hzab (Or.inr rfl)
          · exact h.notMem_of_mem_curve hzC hybD
    exact ⟨Wfull, hfull, hWnonboundary,
      ⟨hC, h.isDrawing.path_isArcBetween hfull hfullne, hpoly,
        haC, hbC, hinter⟩⟩

/-- Every radial half-spoke has arbitrarily small connected tails accumulating at its missing
outer endpoint. -/
theorem exists_halfSpoke_tail {N : ℕ} (hN : 2 ≤ N) (z : Plane)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ A : Set Plane, A ⊆ halfSpoke N z ∧ IsPreconnected A ∧ A ⊆ ball z delta ∧
      z ∈ closure A := by
  let f : ℝ → Plane := fun t => t • z
  have hf : Continuous f := continuous_id.smul continuous_const
  obtain ⟨kappa, hkappa, hclose⟩ :=
    Metric.continuousAt_iff.1 hf.continuousAt delta hdelta
  let mu : ℝ := min ((1 - (N : ℝ)⁻¹) / 2) (kappa / 2)
  have hinv : (N : ℝ)⁻¹ < 1 := inv_cast_lt_one hN
  have hmu : 0 < mu := by
    apply lt_min
    · linarith
    · linarith
  have hmugap : mu ≤ (1 - (N : ℝ)⁻¹) / 2 := min_le_left _ _
  have hmukappa : mu ≤ kappa / 2 := min_le_right _ _
  let a : ℝ := 1 - mu
  have ha : a < 1 := by simp only [a]; linarith
  have hinva : (N : ℝ)⁻¹ ≤ a := by simp only [a]; linarith
  refine ⟨f '' Ico a 1, ?_, ?_, ?_, ?_⟩
  · rintro y ⟨t, ht, rfl⟩
    exact smul_mem_halfSpoke (hinva.trans ht.1) ht.2 z
  · exact ((isConnected_Ico ha).image f hf.continuousOn).isPreconnected
  · rintro y ⟨t, ht, rfl⟩
    rw [mem_ball]
    have htmu : 1 - t ≤ mu := by
      have := ht.1
      simp only [a] at this
      linarith
    have htkappa : dist t 1 < kappa := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2.le)]
      linarith
    simpa only [f, one_smul] using hclose htkappa
  · have h1cl : (1 : ℝ) ∈ closure (Ico a 1) := by
      rw [closure_Ico ha.ne]
      exact ⟨ha.le, le_rfl⟩
    have hclosure := mem_closure_image hf.continuousAt h1cl
    simpa only [f, one_smul] using hclosure

/-- All target-boundary points selected as fresh spoke endpoints by some reverse stage. -/
def quantitativeFreshTargetSet [Infinite γ]
    (P₀ : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (hC : IsSeparating C) (hcycle : S₀.OuterEdgesFormCycle)
    (q : QuantitativeSchedule C) : Set Plane :=
  {z | ∃ n, z ∈ (scheduledQuantitativeSuccessor hC hcycle q n
    (quantitativeStage P₀ hC hcycle q n)).reverse.overlay.fresh}

theorem quantitativeFreshTargetSet_subset [Infinite γ]
    (P₀ : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (hC : IsSeparating C) (hcycle : S₀.OuterEdgesFormCycle)
    (q : QuantitativeSchedule C) :
    quantitativeFreshTargetSet P₀ hC hcycle q ⊆ modelCurve := by
  rintro z ⟨n, hn⟩
  exact (scheduledQuantitativeSuccessor hC hcycle q n
    (quantitativeStage P₀ hC hcycle q n)).reverse.overlay.fresh_mem z hn

/-- The radial half-spoke attached to a fresh target anchor at successor `n` is retained by
the target skeleton of the complete two-sided successor. -/
theorem quantitativeFresh_halfSpoke_subset_targetSkeleton [Infinite γ]
    (P₀ : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (hC : IsSeparating C) (hcycle : S₀.OuterEdgesFormCycle)
    (q : QuantitativeSchedule C) {n : ℕ} {z : Plane}
    (hz : z ∈ (scheduledQuantitativeSuccessor hC hcycle q n
      (quantitativeStage P₀ hC hcycle q n)).reverse.overlay.fresh) :
    halfSpoke (meshCount ((scheduledQuantitativeSuccessor hC hcycle q n
      (quantitativeStage P₀ hC hcycle q n)).reverse.overlay.delta)) z ⊆
      (quantitativeStage P₀ hC hcycle q (n + 1)).tgt.skeletonSet := by
  let w := scheduledQuantitativeSuccessor hC hcycle q n
    (quantitativeStage P₀ hC hcycle q n)
  rw [quantitativeStage_succ]
  change halfSpoke (meshCount w.reverse.overlay.delta) z ⊆ w.pair.tgt.skeletonSet
  intro y hy
  apply w.forward.transition.targetSkeletonSet_subset
  have hyMesh : y ∈ Graph.pointSet
      (squareMesh w.reverse.overlay.delta w.reverse.overlay.fresh (q.anchors n))
      segmentDrawing := by
    rw [squareMesh_pointSet]
    exact spokePiece_seg_subset_cover (two_le_meshCount w.reverse.overlay.delta) hz
      (halfSpoke_subset (two_le_meshCount w.reverse.overlay.delta) z hy)
  have hyOverlay := w.reverse.cover.squareMesh_subset_meshOverlay
    w.reverse.overlay.delta w.reverse.overlay.fresh (q.anchors n) hyMesh
  rw [w.reverse.overlay.transfer.skeletonSet_eq, Graph.pointSet_relabelEdges]
  exact hyOverlay

/-- The selected target anchors are dense on the model curve. -/
theorem quantitativeFreshTargetSet_dense [Infinite γ]
    (P₀ : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (hC : IsSeparating C) (hcycle : S₀.OuterEdgesFormCycle)
    (q : QuantitativeSchedule C) :
    modelCurve ⊆ closure (quantitativeFreshTargetSet P₀ hC hcycle q) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro η hη
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 tendsto_dyadicTargetBound η hη
  let w := scheduledQuantitativeSuccessor hC hcycle q N
    (quantitativeStage P₀ hC hcycle q N)
  obtain ⟨z, hz, hxz⟩ := w.reverse.overlay.fresh_net x hx
  have hboundDist := hN N le_rfl
  have hbound : dyadicTargetBound N < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (dyadicTargetBound_pos N)] at hboundDist
    exact hboundDist
  exact ⟨z, ⟨N, hz⟩,
    lt_trans hxz (lt_trans w.reverse.delta_lt_half_bound (by linarith))⟩

variable {u v : Plane → Plane} (hC : IsJordanCurve C)
  (hu : IsHomeoOn u v C modelCurve)

/-- The target anchor set for the recursion started with the prescribed boundary map. -/
noncomputable def prescribedTargetAnchorSet : Set Plane :=
  let hsep := jordan_curve_theorem hC
  quantitativeFreshTargetSet
    (prescribedAnchoredInitialData hC u v hu).generatedPair hsep
      outerEdgesFormCycle_initialStructure (denseQuantitativeSchedule hsep)

/-- The corresponding source anchors, transported by the prescribed boundary inverse. -/
noncomputable def prescribedSourceAnchorSet : Set Plane :=
  v '' prescribedTargetAnchorSet hC hu

theorem prescribedTargetAnchorSet_subset :
    prescribedTargetAnchorSet hC hu ⊆ modelCurve := by
  exact quantitativeFreshTargetSet_subset
    (prescribedAnchoredInitialData hC u v hu).generatedPair
    (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
      (denseQuantitativeSchedule (jordan_curve_theorem hC))

theorem prescribedTargetAnchorSet_dense :
    modelCurve ⊆ closure (prescribedTargetAnchorSet hC hu) := by
  exact quantitativeFreshTargetSet_dense
    (prescribedAnchoredInitialData hC u v hu).generatedPair
    (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
      (denseQuantitativeSchedule (jordan_curve_theorem hC))

theorem prescribedSourceAnchorSet_subset :
    prescribedSourceAnchorSet hC hu ⊆ C := by
  rintro x ⟨z, hz, rfl⟩
  exact hu.mapsTo_inv (prescribedTargetAnchorSet_subset hC hu hz)

/-- Density pulls back through the inverse side of a relative homeomorphism. -/
theorem IsHomeoOn.subset_closure_image_inv
    {f g : Plane → Plane} {s t A : Set Plane}
    (h : IsHomeoOn f g s t) (hA : A ⊆ t) (hdense : t ⊆ closure A) :
    s ⊆ closure (g '' A) := by
  intro x hx
  have hfx : f x ∈ t := h.mapsTo hx
  have hcont : ContinuousWithinAt g A (f x) :=
    (h.continuousOn_inv (f x) hfx).mono hA
  have hcl : g (f x) ∈ closure (g '' A) :=
    hcont.mem_closure_image (hdense hfx)
  rwa [h.invOn.1 hx] at hcl

/- Density transports back through the prescribed boundary homeomorphism. -/
theorem prescribedSourceAnchorSet_dense :
    C ⊆ closure (prescribedSourceAnchorSet hC hu) := by
  exact IsHomeoOn.subset_closure_image_inv hu
    (prescribedTargetAnchorSet_subset hC hu)
    (prescribedTargetAnchorSet_dense hC hu)

/-- Every stage skeleton homeomorphism still agrees with the prescribed boundary map. -/
theorem prescribedJordanStage_homeo_eq_boundary (n : ℕ) :
    EqOn ((prescribedJordanStageSequence hC u v hu).stage n).homeo.toFun u C := by
  intro x hx
  let T := prescribedJordanStageSequence hC u v hu
  have hxouter : x ∈ (T.stage n).src.outerSet := by
    rw [(T.stage n).src_isWeaklyAdmissible.outerSet_eq]
    exact hx
  have hxskel : x ∈ (T.stage n).src.skeletonSet :=
    (T.stage n).src.outerSet_subset_skeletonSet hxouter
  exact (T.F_eq_skelHomeo hxskel (Or.inl hx)).symm.trans
    (prescribedJordanStageSequence_F_eq_boundary hC u v hu hx)

/-- On the model curve, the inverse of every finite-stage skeleton map is the prescribed
boundary inverse. -/
theorem prescribedJordanStage_invFun_eq_boundaryInv (n : ℕ) {z : Plane}
    (hz : z ∈ modelCurve) :
    ((prescribedJordanStageSequence hC u v hu).stage n).homeo.invFun z = v z := by
  let T := prescribedJordanStageSequence hC u v hu
  let x := (T.stage n).homeo.invFun z
  have hzouter : z ∈ (T.stage n).tgt.outerSet := by
    rw [(T.stage n).tgt_isWeaklyAdmissible.outerSet_eq]
    exact hz
  have hzskel : z ∈ (T.stage n).tgt.skeletonSet :=
    (T.stage n).tgt.outerSet_subset_skeletonSet hzouter
  have hxouter : x ∈ (T.stage n).src.outerSet := by
    rw [← (T.stage n).homeo.symm.image_outerSet]
    exact ⟨z, hzouter, rfl⟩
  have hxC : x ∈ C := by
    rw [(T.stage n).src_isWeaklyAdmissible.outerSet_eq] at hxouter
    exact hxouter
  apply hu.injOn hxC (hu.mapsTo_inv hz)
  calc
    u x = (T.stage n).homeo.toFun x :=
      (prescribedJordanStage_homeo_eq_boundary hC hu n hxC).symm
    _ = z := (T.stage n).homeo.rightInvOn hzskel
    _ = u (v z) := (hu.invOn.2 hz).symm

/-- Every noninitial prescribed stage is source-admissible; it is the output of the forward
half of the preceding quantitative successor. -/
theorem prescribedJordanStage_succ_src_isAdmissible (n : ℕ) :
    ((prescribedJordanStageSequence hC u v hu).stage (n + 1)).src.IsAdmissible
      C (C ∪ inside C) := by
  change (quantitativeStage
    (prescribedAnchoredInitialData hC u v hu).generatedPair
    (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
    (denseQuantitativeSchedule (jordan_curve_theorem hC)) (n + 1)).src.IsAdmissible
      C (C ∪ inside C)
  rw [quantitativeStage_succ]
  exact (scheduledQuantitativeSuccessor
    (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
    (denseQuantitativeSchedule (jordan_curve_theorem hC)) n
    (quantitativeStage
      (prescribedAnchoredInitialData hC u v hu).generatedPair
      (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
      (denseQuantitativeSchedule (jordan_curve_theorem hC)) n)).forward.forward.src_isAdmissible

/-- Each transported source anchor comes with the reverse stage at which it was selected and
the exact finite-stage source endpoint realizing it. -/
theorem prescribedSourceAnchorSet_stageWitness {c : Plane}
    (hc : c ∈ prescribedSourceAnchorSet hC hu) :
    ∃ n z, z ∈ (scheduledQuantitativeSuccessor
        (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
        (denseQuantitativeSchedule (jordan_curve_theorem hC)) n
        ((prescribedJordanStageSequence hC u v hu).stage n)).reverse.overlay.fresh ∧
      c = v z ∧
      ((prescribedJordanStageSequence hC u v hu).stage n).homeo.invFun z = c := by
  obtain ⟨z, hz, rfl⟩ := hc
  obtain ⟨n, hn⟩ := hz
  refine ⟨n, z, hn, rfl, ?_⟩
  apply prescribedJordanStage_invFun_eq_boundaryInv hC hu n
  exact prescribedTargetAnchorSet_subset hC hu ⟨n, hn⟩

/-- Every selected source anchor is approached by the open nonboundary part of one finite-stage
skeleton.  This retains precisely the finite combinatorial germ needed to find an incident
nonboundary edge after making the anchor a vertex. -/
theorem prescribedSourceAnchorSet_stageClosure {c : Plane}
    (hc : c ∈ prescribedSourceAnchorSet hC hu) :
    ∃ n, c ∈ closure
      (((prescribedJordanStageSequence hC u v hu).stage (n + 1)).src.skeletonSet \ C) := by
  obtain ⟨n, z, hz, hcz, -⟩ := prescribedSourceAnchorSet_stageWitness hC hu hc
  let T := prescribedJordanStageSequence hC u v hu
  let w := scheduledQuantitativeSuccessor
    (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
    (denseQuantitativeSchedule (jordan_curve_theorem hC)) n (T.stage n)
  change z ∈ w.reverse.overlay.fresh at hz
  have hzCurve : z ∈ modelCurve := w.reverse.overlay.fresh_mem z hz
  have hhalf : halfSpoke (meshCount w.reverse.overlay.delta) z ⊆
      (T.stage (n + 1)).tgt.skeletonSet := by
    change halfSpoke (meshCount w.reverse.overlay.delta) z ⊆
      (quantitativeStage
        (prescribedAnchoredInitialData hC u v hu).generatedPair
        (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
        (denseQuantitativeSchedule (jordan_curve_theorem hC)) (n + 1)).tgt.skeletonSet
    exact quantitativeFresh_halfSpoke_subset_targetSkeleton
      (prescribedAnchoredInitialData hC u v hu).generatedPair
      (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
      (denseQuantitativeSchedule (jordan_curve_theorem hC)) hz
  have hzSkel : z ∈ (T.stage (n + 1)).tgt.skeletonSet := by
    have hzOuter : z ∈ (T.stage (n + 1)).tgt.outerSet := by
      rw [(T.stage (n + 1)).tgt_isWeaklyAdmissible.outerSet_eq]
      exact hzCurve
    exact (T.stage (n + 1)).tgt.outerSet_subset_skeletonSet hzOuter
  obtain ⟨A, hAhalf, -, -, hzA⟩ := exists_halfSpoke_tail
    (two_le_meshCount w.reverse.overlay.delta) z one_pos
  have hzHalf : z ∈ closure (halfSpoke (meshCount w.reverse.overlay.delta) z) :=
    closure_mono hAhalf hzA
  have hInvImage : (T.stage (n + 1)).homeo.invFun ''
      halfSpoke (meshCount w.reverse.overlay.delta) z ⊆
        (T.stage (n + 1)).src.skeletonSet \ C := by
    rintro x ⟨y, hyHalf, rfl⟩
    have hySkel : y ∈ (T.stage (n + 1)).tgt.skeletonSet := hhalf hyHalf
    have hxSkel : (T.stage (n + 1)).homeo.invFun y ∈
        (T.stage (n + 1)).src.skeletonSet := by
      rw [← (T.stage (n + 1)).homeo.symm.image_skeletonSet]
      exact ⟨y, hySkel, rfl⟩
    refine ⟨hxSkel, fun hxC => ?_⟩
    have hxOuter : (T.stage (n + 1)).homeo.invFun y ∈
        (T.stage (n + 1)).src.outerSet := by
      rw [(T.stage (n + 1)).src_isWeaklyAdmissible.outerSet_eq]
      exact hxC
    have hyOuter : y ∈ (T.stage (n + 1)).tgt.outerSet := by
      rw [← (T.stage (n + 1)).homeo.image_outerSet]
      exact ⟨(T.stage (n + 1)).homeo.invFun y, hxOuter,
        (T.stage (n + 1)).homeo.rightInvOn hySkel⟩
    have hyCurve : y ∈ modelCurve := by
      rw [← (T.stage (n + 1)).tgt_isWeaklyAdmissible.outerSet_eq]
      exact hyOuter
    exact halfSpoke_disjoint_modelCurve
      (two_le_meshCount w.reverse.overlay.delta) hzCurve y hyHalf hyCurve
  have hInvClosure : (T.stage (n + 1)).homeo.invFun z ∈ closure
      ((T.stage (n + 1)).homeo.invFun ''
        halfSpoke (meshCount w.reverse.overlay.delta) z) := by
    have hcont :=
      ((T.stage (n + 1)).homeo.continuousOn_invFun z hzSkel).mono hhalf
    exact ContinuousWithinAt.mem_closure_image hcont hzHalf
  refine ⟨n, ?_⟩
  have hcInv : (T.stage (n + 1)).homeo.invFun z = c := by
    rw [prescribedJordanStage_invFun_eq_boundaryInv hC hu (n + 1) hzCurve, ← hcz]
  rw [← hcInv]
  exact closure_mono hInvImage hInvClosure

/-- The dense prescribed anchor set has the spoke germs required by boundary continuity.  A
fresh radial target segment is already present at the reverse half-stage; target-skeleton
monotonicity retains it through the following forward refinement, and the finite-stage inverse
transports an arbitrarily short tail into the Jordan domain. -/
theorem prescribedSourceAnchorSet_hasSpokes :
    HasSpokes C (prescribedSourceAnchorSet hC hu) u
      (prescribedJordanStageSequence hC u v hu).limitTower.F := by
  intro c hc epsilon hepsilon
  obtain ⟨n, z, hz, hcz, -⟩ := prescribedSourceAnchorSet_stageWitness hC hu hc
  let T := prescribedJordanStageSequence hC u v hu
  let w := scheduledQuantitativeSuccessor
    (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
    (denseQuantitativeSchedule (jordan_curve_theorem hC)) n (T.stage n)
  change z ∈ w.reverse.overlay.fresh at hz
  have hzCurve : z ∈ modelCurve := w.reverse.overlay.fresh_mem z hz
  have hhalf : halfSpoke (meshCount w.reverse.overlay.delta) z ⊆
      (T.stage (n + 1)).tgt.skeletonSet := by
    change halfSpoke (meshCount w.reverse.overlay.delta) z ⊆
      (quantitativeStage
        (prescribedAnchoredInitialData hC u v hu).generatedPair
        (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
        (denseQuantitativeSchedule (jordan_curve_theorem hC)) (n + 1)).tgt.skeletonSet
    exact quantitativeFresh_halfSpoke_subset_targetSkeleton
      (prescribedAnchoredInitialData hC u v hu).generatedPair
      (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
      (denseQuantitativeSchedule (jordan_curve_theorem hC)) hz
  have hzSkel : z ∈ (T.stage (n + 1)).tgt.skeletonSet := by
    have hzOuter : z ∈ (T.stage (n + 1)).tgt.outerSet := by
      rw [(T.stage (n + 1)).tgt_isWeaklyAdmissible.outerSet_eq]
      exact hzCurve
    exact (T.stage (n + 1)).tgt.outerSet_subset_skeletonSet hzOuter
  obtain ⟨delta, hdelta, hclose⟩ := Metric.continuousWithinAt_iff.1
    ((T.stage (n + 1)).homeo.continuousOn_invFun z hzSkel) epsilon hepsilon
  obtain ⟨A, hAhalf, hAconn, hAball, hzcl⟩ :=
    exists_halfSpoke_tail (two_le_meshCount w.reverse.overlay.delta) z hdelta
  have hAskel : A ⊆ (T.stage (n + 1)).tgt.skeletonSet := hAhalf.trans hhalf
  let J : Set Plane := (T.stage (n + 1)).homeo.invFun '' A
  have hJinside : J ⊆ inside C := by
    rintro x ⟨y, hyA, rfl⟩
    have hySkel : y ∈ (T.stage (n + 1)).tgt.skeletonSet := hAskel hyA
    have hxSkel : (T.stage (n + 1)).homeo.invFun y ∈
        (T.stage (n + 1)).src.skeletonSet := by
      rw [← (T.stage (n + 1)).homeo.symm.image_skeletonSet]
      exact ⟨y, hySkel, rfl⟩
    have hxDom : (T.stage (n + 1)).homeo.invFun y ∈ C ∪ inside C :=
      (T.stage (n + 1)).src_isCellDecomposition.skeletonSet_subset_domain hxSkel
    apply hxDom.resolve_left
    intro hxC
    have hxOuter : (T.stage (n + 1)).homeo.invFun y ∈
        (T.stage (n + 1)).src.outerSet := by
      rw [(T.stage (n + 1)).src_isWeaklyAdmissible.outerSet_eq]
      exact hxC
    have hyOuter : y ∈ (T.stage (n + 1)).tgt.outerSet := by
      rw [← (T.stage (n + 1)).homeo.image_outerSet]
      exact ⟨(T.stage (n + 1)).homeo.invFun y, hxOuter,
        (T.stage (n + 1)).homeo.rightInvOn hySkel⟩
    have hyCurve : y ∈ modelCurve := by
      rw [← (T.stage (n + 1)).tgt_isWeaklyAdmissible.outerSet_eq]
      exact hyOuter
    exact halfSpoke_disjoint_modelCurve
      (two_le_meshCount w.reverse.overlay.delta) hzCurve y (hAhalf hyA) hyCurve
  have hJconn : IsPreconnected J := by
    exact hAconn.image (T.stage (n + 1)).homeo.invFun
      ((T.stage (n + 1)).homeo.continuousOn_invFun.mono hAskel)
  have hstageInv : (T.stage (n + 1)).homeo.invFun z = v z :=
    prescribedJordanStage_invFun_eq_boundaryInv hC hu (n + 1) hzCurve
  have hJball : J ⊆ ball c epsilon := by
    rintro x ⟨y, hyA, rfl⟩
    rw [mem_ball, hcz, ← hstageInv]
    exact hclose (hAskel hyA) (hAball hyA)
  have hccl : c ∈ closure J := by
    have hcont :=
      ((T.stage (n + 1)).homeo.continuousOn_invFun z hzSkel).mono hAskel
    have hcl := ContinuousWithinAt.mem_closure_image hcont hzcl
    rw [hstageInv, ← hcz] at hcl
    exact hcl
  have hAim : A ⊆ T.limitTower.F '' J := by
    intro y hyA
    have hySkel : y ∈ (T.stage (n + 1)).tgt.skeletonSet := hAskel hyA
    have hxSkel : (T.stage (n + 1)).homeo.invFun y ∈
        (T.stage (n + 1)).src.skeletonSet := by
      rw [← (T.stage (n + 1)).homeo.symm.image_skeletonSet]
      exact ⟨y, hySkel, rfl⟩
    have hxDom : (T.stage (n + 1)).homeo.invFun y ∈ C ∪ inside C :=
      (T.stage (n + 1)).src_isCellDecomposition.skeletonSet_subset_domain hxSkel
    refine ⟨(T.stage (n + 1)).homeo.invFun y, ⟨y, hyA, rfl⟩, ?_⟩
    rw [T.F_eq_skelHomeo hxSkel hxDom,
      (T.stage (n + 1)).homeo.rightInvOn hySkel]
  have huc : u c = z := by
    rw [hcz]
    exact hu.invOn.2 hzCurve
  refine ⟨J, hJinside, hJconn, hJball, hccl, ?_⟩
  rw [huc]
  exact closure_mono hAim hzcl

/-- Any two distinct prescribed anchors are joined by a finite-stage crosscut, and the same
abstract edge path in the matched target skeleton is its image.  The limit map agrees with
that finite skeleton map on the source crosscut. -/
theorem prescribedSourceAnchorSet_hasAnchorCrosscuts :
    HasAnchorCrosscuts C (prescribedSourceAnchorSet hC hu) u
      (prescribedJordanStageSequence hC u v hu).limitTower.F := by
  classical
  intro a b ha hb hab
  have haC : a ∈ C := prescribedSourceAnchorSet_subset hC hu ha
  have hbC : b ∈ C := prescribedSourceAnchorSet_subset hC hu hb
  obtain ⟨na, hacl⟩ := prescribedSourceAnchorSet_stageClosure hC hu ha
  obtain ⟨nb, hbcl⟩ := prescribedSourceAnchorSet_stageClosure hC hu hb
  let T := prescribedJordanStageSequence hC u v hu
  let N := max na nb
  let P := T.stage (N + 1)
  have hna : na + 1 ≤ N + 1 := Nat.add_le_add_right (Nat.le_max_left na nb) 1
  have hnb : nb + 1 ≤ N + 1 := Nat.add_le_add_right (Nat.le_max_right na nb) 1
  have haclP : a ∈ closure (P.src.skeletonSet \ C) := by
    apply closure_mono ?_ hacl
    rintro x ⟨hx, hxC⟩
    exact ⟨T.limitTower.skeletonSet_mono_le hna hx, hxC⟩
  have hbclP : b ∈ closure (P.src.skeletonSet \ C) := by
    apply closure_mono ?_ hbcl
    rintro x ⟨hx, hxC⟩
    exact ⟨T.limitTower.skeletonSet_mono_le hnb hx, hxC⟩
  have haSkel : a ∈ P.src.skeletonSet := by
    apply P.src.outerSet_subset_skeletonSet
    rw [P.src_isWeaklyAdmissible.outerSet_eq]
    exact haC
  have hbSkel : b ∈ P.src.skeletonSet := by
    apply P.src.outerSet_subset_skeletonSet
    rw [P.src_isWeaklyAdmissible.outerSet_eq]
    exact hbC
  obtain ⟨r⟩ := P.exists_subdivideSetData ((Set.finite_singleton b).insert a) (by
    rintro x (rfl | rfl)
    · exact haSkel
    · exact hbSkel)
  have haV : a ∈ V(r.pair.src.graph) := r.vertexSet_subset (Or.inl rfl)
  have hbV : b ∈ V(r.pair.src.graph) := r.vertexSet_subset (Or.inr rfl)
  have haclr : a ∈ closure (r.pair.src.skeletonSet \ C) := by
    rw [r.skeletonSet_eq]
    exact haclP
  have hbclr : b ∈ closure (r.pair.src.skeletonSet \ C) := by
    rw [r.skeletonSet_eq]
    exact hbclP
  have hPAdmissible : P.src.IsAdmissible C (C ∪ inside C) :=
    prescribedJordanStage_succ_src_isAdmissible hC hu N
  have hrAdmissible : r.pair.src.IsAdmissible C (C ∪ inside C) := by
    apply r.pair.src_isAdmissible
    rw [r.pair.src_nonboundary_eq, r.skeletonSet_eq, ← P.src_nonboundary_eq]
    exact hPAdmissible.isConnected_nonboundary
  have hrTargetAdmissible :
      r.pair.tgt.IsAdmissible modelCurve (Plane.closedSquare 0 1) :=
    r.pair.tgt_isAdmissible hrAdmissible.isConnected_nonboundary
  have : r.pair.src.graph.Finite := CellStructure.Realization.finite_graph r.pair.src
  have hsourceStage := hrAdmissible.isStageOn
  have htargetStage : Graph.IsStageOn r.pair.tgt.graph r.pair.tgt.drawing
      modelCurve (inside modelCurve) := by
    apply CellStructure.Realization.IsAdmissible.isStageOn
    rw [modelCurve_union_inside]
    exact hrTargetAdmissible
  obtain ⟨ea, hea⟩ :=
    Graph.IsDrawing.exists_nonboundary_incident_of_mem_closure
      (G := r.pair.src.graph) (drawing := r.pair.src.drawing) (C := C)
      r.pair.src.isDrawing haV haC haclr
  obtain ⟨eb, heb⟩ :=
    Graph.IsDrawing.exists_nonboundary_incident_of_mem_closure
      (G := r.pair.src.graph) (drawing := r.pair.src.drawing) (C := C)
      r.pair.src.isDrawing hbV hbC hbclr
  obtain ⟨W, hWsrc, hWnonboundary, hPcross⟩ :=
    Graph.IsStageOn.exists_crosscut_path hsourceStage hC hab haC hbC
      ⟨ea, hea⟩ ⟨eb, heb⟩
  let Q : Set Plane := Graph.edgesCover r.pair.src.drawing W
  let Q' : Set Plane := r.pair.homeo.toFun '' Q
  have hQSkel : Q ⊆ r.pair.src.skeletonSet :=
    Graph.edgesCover_subset_pointSet (fun e he => hWsrc.edge_mem he)
  have hWedge : ∀ e ∈ W, e ∈ E(r.pair.str.skel) := by
    intro e he
    rw [← r.pair.src.edgeSet_graph]
    exact hWsrc.edge_mem he
  have hWnotOuter : ∀ e ∈ W, e ∉ E(r.pair.str.outerGraph) := by
    intro e he heOuter
    apply hWnonboundary e he
    intro x hx
    have hxOuter : x ∈ r.pair.src.outerSet :=
      Graph.edgeArc_subset_pointSet (by
        rw [Graph.edgeSet_map]
        exact heOuter) hx
    rwa [r.pair.src_isWeaklyAdmissible.outerSet_eq] at hxOuter
  rw [CellStructure.Realization.vertexSet_graph] at haV hbV
  obtain ⟨alpha, halpha, halphaPos⟩ := haV
  obtain ⟨beta, hbeta, hbetaPos⟩ := hbV
  have hsrcPathMapped : (r.pair.str.skel.map r.pair.src.pos).IsPath
      (r.pair.src.pos alpha) W (r.pair.src.pos beta) := by
    rw [halphaPos, hbetaPos]
    exact hWsrc
  obtain ⟨beta', hAbstractPath, hbeta'Pos⟩ :=
    Graph.IsPath.exists_lift_map r.pair.src.injOn_pos halpha hsrcPathMapped
  have hbeta'eq : beta' = beta :=
    r.pair.src.injOn_pos hAbstractPath.right_mem hbeta hbeta'Pos
  subst beta'
  have htargetPath : r.pair.tgt.graph.IsPath
      (r.pair.tgt.pos alpha) W (r.pair.tgt.pos beta) := by
    exact Graph.IsPath.map r.pair.tgt.injOn_pos hAbstractPath
  have htargetPoly : IsPolygonal (Graph.edgesCover r.pair.tgt.drawing W) :=
    Graph.IsDrawing.isPolygonal_edgesCover_of_mem r.pair.tgt.isDrawing
      htargetPath.isWalk (hWsrc.ne_nil hab) (fun e he =>
        hrTargetAdmissible.isPolygonal (hWedge e he) (hWnotOuter e he))
  have hQ'image : Q' = Graph.edgesCover r.pair.tgt.drawing W := by
    exact CellStructure.SkeletonHomeo.image_edgesCover r.pair.homeo hWedge
  have hga : r.pair.homeo.toFun a = u a := by
    calc
      r.pair.homeo.toFun a = P.homeo.toFun a := r.homeo_eqOn haSkel
      _ = u a := prescribedJordanStage_homeo_eq_boundary hC hu (N + 1) haC
  have hgb : r.pair.homeo.toFun b = u b := by
    calc
      r.pair.homeo.toFun b = P.homeo.toFun b := r.homeo_eqOn hbSkel
      _ = u b := prescribedJordanStage_homeo_eq_boundary hC hu (N + 1) hbC
  have hQ'target : IsCrosscut modelCurve Q'
      (r.pair.homeo.toFun a) (r.pair.homeo.toFun b) := by
    apply hPcross.image_of_injOn hQSkel r.pair.homeo.continuousOn_toFun
      r.pair.homeo.injOn isJordanCurve_modelCurve
    · change IsPolygonal Q'
      rw [hQ'image]
      exact htargetPoly
    · rw [hga]
      exact hu.mapsTo haC
    · rw [hgb]
      exact hu.mapsTo hbC
    · rintro y ⟨x, ⟨hxQ, hyEnds⟩, rfl⟩
      have hxSkel : x ∈ r.pair.src.skeletonSet := hQSkel hxQ
      have hySkel : r.pair.homeo.toFun x ∈ r.pair.tgt.skeletonSet := by
        rw [← r.pair.homeo.image_skeletonSet]
        exact Set.mem_image_of_mem _ hxSkel
      apply htargetStage.pointSet_diff_subset
      refine ⟨hySkel, fun hyCurve => ?_⟩
      have hyOuter : r.pair.homeo.toFun x ∈ r.pair.tgt.outerSet := by
        rw [r.pair.tgt_isWeaklyAdmissible.outerSet_eq]
        exact hyCurve
      have hxOuter : x ∈ r.pair.src.outerSet := by
        rw [← r.pair.homeo.symm.image_outerSet]
        exact ⟨r.pair.homeo.toFun x, hyOuter,
          r.pair.homeo.leftInvOn hxSkel⟩
      have hxC : x ∈ C := by
        rw [← r.pair.src_isWeaklyAdmissible.outerSet_eq]
        exact hxOuter
      have hxEnds : x ∈ ({a, b} : Set Plane) := by
        have hxInter : x ∈ Q ∩ C := ⟨hxQ, hxC⟩
        rw [hPcross.inter_eq] at hxInter
        exact hxInter
      rcases hxEnds with rfl | rfl
      · exact hyEnds (Or.inl rfl)
      · exact hyEnds (Or.inr rfl)
  have hFQ : Set.EqOn T.limitTower.F r.pair.homeo.toFun (Q \ {a, b}) := by
    intro x hx
    have hxP : x ∈ P.src.skeletonSet := by
      rw [← r.skeletonSet_eq]
      exact hQSkel hx.1
    have hxDom : x ∈ C ∪ inside C :=
      P.src_isCellDecomposition.skeletonSet_subset_domain hxP
    calc
      T.limitTower.F x = P.homeo.toFun x := T.F_eq_skelHomeo hxP hxDom
      _ = r.pair.homeo.toFun x := (r.homeo_eqOn hxP).symm
  have hagree : T.limitTower.F '' (Q \ {a, b}) =
      Q' \ {r.pair.homeo.toFun a, r.pair.homeo.toFun b} := by
    exact image_sdiff_eq_of_eqOn hQSkel r.pair.homeo.injOn
      hPcross.arc.left_mem hPcross.arc.right_mem hFQ
  refine ⟨Q, Q', hPcross, ?_, ?_⟩
  · simpa only [hga, hgb] using hQ'target
  · simpa only [hga, hgb] using hagree

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/BoundaryAnchors.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/JordanSchoenflies.lean ======
section


/-!
# The Jordan–Schönflies theorem

The quantitative stage recursion supplies the interior homeomorphism.  Its fresh target nets
give a dense source anchor set; radial mesh spokes supply the boundary germs, and finite-stage
nonboundary edge paths supply matched crosscuts. These data prove `HasLimitHomeomorphism`, then
`SquareExtension`, and finally the relative Jordan–Schönflies theorem.

## Blueprint

The declarations below close `thm:square-extension` and `thm:main`; the intervening square
reduction, closed-interior, pointed, and exterior extensions are supplied by `Endgame.lean`.
-/

open Set

namespace Schoenflies

/-- All four inputs to boundary continuity are supplied by the prescribed quantitative stage
sequence. -/
theorem hasLimitHomeomorphism : HasLimitHomeomorphism := by
  intro C u v hC hu
  let T := prescribedJordanStageSequence hC u v hu
  exact ⟨prescribedSourceAnchorSet hC hu, T.limitTower.F, T.limitTower.inv,
    prescribedSourceAnchorSet_subset hC hu,
    prescribedSourceAnchorSet_dense hC hu,
    T.isHomeoOn_F,
    prescribedSourceAnchorSet_hasAnchorCrosscuts hC hu,
    prescribedSourceAnchorSet_hasSpokes hC hu⟩

/-- **`thm:square-extension`.** Every homeomorphism from a Jordan curve to the boundary of the
model square extends over the corresponding closed domains. -/
theorem squareExtension : SquareExtension :=
  squareExtension_of_hasLimitHomeomorphism hasLimitHomeomorphism

variable {C C' : Set Plane}

/-- **The relative Jordan–Schönflies theorem**, in the unbundled `IsHomeoOn` form. -/
theorem jordan_schoenflies {f g : Plane → Plane}
    (hC : IsJordanCurve C) (hC' : IsJordanCurve C') (hfg : IsHomeoOn f g C C') :
    ∃ F G : Plane → Plane, IsHomeoOn F G univ univ ∧ EqOn F f C :=
  jordan_schoenflies_of_squareExtension squareExtension hC hC' hfg

/-- **The relative Jordan–Schönflies theorem**, packaged as a plane
self-homeomorphism. -/
theorem jordan_schoenflies_homeomorph {f g : Plane → Plane}
    (hC : IsJordanCurve C) (hC' : IsJordanCurve C') (hfg : IsHomeoOn f g C C') :
    ∃ F : Plane ≃ₜ Plane, EqOn F f C :=
  jordan_schoenflies_homeomorph_of_squareExtension squareExtension hC hC' hfg

/-- **The blueprint's bundled statement.** Every homeomorphism between two
Jordan curves extends to a self-homeomorphism of the plane. -/
theorem jordan_schoenflies_of_homeomorph
    (hC : IsJordanCurve C) (hC' : IsJordanCurve C') (e : ↥C ≃ₜ ↥C') :
    ∃ F : Plane ≃ₜ Plane, ∀ z : ↥C, F z = e z :=
  jordan_schoenflies_of_homeomorph_of_squareExtension squareExtension hC hC' e

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/JordanSchoenflies.lean ======
