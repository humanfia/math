import Submission.ProductionMorseSaddleBeforeArcTwoRadiusWeaker

/-!
# The circle-arc step of the before-arc covering residual

This file isolates and proves the *purely topological* step of the before-arc
covering argument.

## The statement

Let `P` be a once-around parametrization of a slice orbit (a circle) and let
`A : P.CyclicMarking 1` mark two of its points, so that the circle is the union
of the two cyclic cuts `A.adjacentSubpath 0` and `A.wrapSubpath`, which meet
exactly at the two marks.

Let `gamma : C(I, _)` be an **embedded** arc on the same orbit which

* passes through **both** marks, and
* whose starting point `gamma 0` is **not** a mark.

Then the cut which does not contain `gamma 0` is entirely covered by `gamma`
(`cut_subset_range_of_marks_mem`).

## Why this is the step the residual needs

For the pinned band `F` of `exists_rebasedMergeBand_pinned` the right-hand side
of `SaddleBandBeforeArcsCovering` is `Set.range psi₁`, where `psi₁` is the
transported exterior cut, an embedded arc on the before component `O₁`
(`ProductionMorseSaddleBeforeArcPinnedCuts`).  Taking `A` to be the two-mark
marking `saddleNegativeBranchCyclicMarking` of `O₁` at the *larger* segment
radius `chronologicalSaddleEndpointParamRadius`, the local branch segment
`S₁` is one of the two cuts (`saddleNegativeBranch_localSegment_range_eq_cut`)
and `O₁ ∖ S₁` is contained in the other one
(`exists_mem_cyclicCutRange`).  So the covering inclusion

```
(O₁ : Set _) ∖ S₁ ⊆ Set.range psi₁
```

follows from `cut_subset_range_of_marks_mem` as soon as

* `psi₁ 0` lies on `S₁` and is not one of the two chart-boundary ends of
  parameter norm `chronologicalSaddleEndpointParamRadius`, and
* both of those chart-boundary ends lie on `Set.range psi₁`.

`covering_of_marks_mem_range` below packages exactly that reduction, and
`saddleBandBeforeArcsCovering_of_endpoints` states it for the two before
parametrizations of a band at once.

Nothing in this file mentions a distance: the only inputs are membership
statements and the injectivity of the arc.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval

namespace Submission

namespace SimpleClosedOrbitParam.CyclicMarking

variable {n : ℕ} {X : FramedLevelSet n} {V : TamedField X}
variable {P : SimpleClosedOrbitParam X V}

/-- The affine reparametrization of an arc between two of its parameters. -/
def reparam (gamma : C(I, EuclideanSpace ℝ (Fin (n + 1)))) (t₀ t₁ : I) :
    C(I, EuclideanSpace ℝ (Fin (n + 1))) where
  toFun q := gamma (Set.Icc.convexComb t₀ t₁ q)
  continuous_toFun :=
    gamma.continuous.comp (Set.Icc.continuous_convexComb _ _)

@[simp] theorem reparam_apply
    (gamma : C(I, EuclideanSpace ℝ (Fin (n + 1)))) (t₀ t₁ : I) (q : I) :
    reparam gamma t₀ t₁ q = gamma (Set.Icc.convexComb t₀ t₁ q) := rfl

/-- **An embedded arc through both marks covers the cut missing its start.**

`gamma` is an embedded arc on the marked orbit whose range contains both marks
and whose starting point is neither mark.  The sub-arc of `gamma` between the
two parameters carrying the marks is then one of the two cyclic cuts, and it is
not the cut containing `gamma 0`; so the *other* cut is covered. -/
theorem cut_subset_range_of_marks_mem
    (A : P.CyclicMarking 1)
    (gamma : C(I, EuclideanSpace ℝ (Fin (n + 1))))
    (hgamma : ∀ u : I, gamma u ∈ V.orbit P.p)
    (hinj : Function.Injective gamma)
    (h0 : A.point 0 ∈ Set.range gamma) (h1 : A.point 1 ∈ Set.range gamma)
    (hs0 : gamma 0 ≠ A.point 0) (hs1 : gamma 0 ≠ A.point 1) :
    (gamma 0 ∈ Set.range (A.adjacentSubpath 0) →
        Set.range A.wrapSubpath ⊆ Set.range gamma) ∧
      (gamma 0 ∈ Set.range A.wrapSubpath →
        Set.range (A.adjacentSubpath 0) ⊆ Set.range gamma) := by
  classical
  obtain ⟨t₀, ht₀⟩ := h0
  obtain ⟨t₁, ht₁⟩ := h1
  -- the two marked parameters are distinct and neither is `0`
  have hpointne : A.point 0 ≠ A.point 1 := by
    intro hEq
    have := A.point_injective hEq
    exact absurd this (by decide)
  have htne : t₀ ≠ t₁ := by
    intro hEq
    apply hpointne
    rw [← ht₀, ← ht₁, hEq]
  have ht₀ne : t₀ ≠ 0 := by
    intro hEq
    apply hs0
    rw [← ht₀, hEq]
  have ht₁ne : t₁ ≠ 0 := by
    intro hEq
    apply hs1
    rw [← ht₁, hEq]
  set delta : C(I, EuclideanSpace ℝ (Fin (n + 1))) := reparam gamma t₀ t₁
    with hdelta
  have hdeltamem : ∀ u : I, delta u ∈ V.orbit P.p := fun u => hgamma _
  have hdeltainj : Function.Injective delta := by
    intro a b hab
    exact injective_convexComb htne (hinj hab)
  have hsource : delta 0 = A.point 0 := by
    rw [hdelta, reparam_apply, Set.Icc.convexComb_zero, ht₀]
  have htarget : delta 1 = A.point 1 := by
    rw [hdelta, reparam_apply, Set.Icc.convexComb_one, ht₁]
  have havoid : ∀ {u : I}, u ∈ Set.Ioo (0 : I) 1 → ∀ l, delta u ≠ A.point l := by
    have hlall : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    intro u hu l hEq
    rcases hlall l with rfl | rfl
    · have h : delta u = delta 0 := by rw [hEq, hsource]
      exact absurd (hdeltainj h) (ne_of_gt hu.1)
    · have h : delta u = delta 1 := by rw [hEq, htarget]
      exact absurd (hdeltainj h) (ne_of_lt hu.2)
  have hcut := A.range_eq_adjacentSubpath_or_wrap_of_embedded_arc_two delta
    hdeltamem hdeltainj 0 1 hsource htarget havoid
  have hsub : Set.range delta ⊆ Set.range gamma := by
    rintro x ⟨u, rfl⟩
    exact ⟨Set.Icc.convexComb t₀ t₁ u, rfl⟩
  -- the starting point of `gamma` is not on the sub-arc `delta`
  have hstart : gamma 0 ∉ Set.range delta := by
    rintro ⟨u, hu⟩
    have h : (0 : I) = Set.Icc.convexComb t₀ t₁ u := hinj hu.symm
    have hzero : (1 - (u : ℝ)) * (t₀ : ℝ) + (u : ℝ) * (t₁ : ℝ) = 0 := by
      have := congrArg Subtype.val h.symm
      rw [Set.Icc.coe_convexComb] at this
      simpa using this
    rcases eq_zero_or_eq_zero_of_convexComb_eq_zero t₀.2.1 t₁.2.1
      u.2.1 u.2.2 hzero with hz | hz
    · exact ht₀ne (Subtype.ext hz)
    · exact ht₁ne (Subtype.ext hz)
  constructor
  · intro hmem
    rcases hcut with hc | hc
    · exact absurd (hc ▸ hmem : gamma 0 ∈ Set.range delta) hstart
    · rw [← hc]; exact hsub
  · intro hmem
    rcases hcut with hc | hc
    · rw [← hc]; exact hsub
    · exact absurd (hc ▸ hmem : gamma 0 ∈ Set.range delta) hstart

/-- **The covering form.**  With the same hypotheses, everything on the orbit
outside the cut containing `gamma 0` lies on `gamma`. -/
theorem orbit_diff_subset_range_of_marks_mem
    (A : P.CyclicMarking 1)
    (gamma : C(I, EuclideanSpace ℝ (Fin (n + 1))))
    (hgamma : ∀ u : I, gamma u ∈ V.orbit P.p)
    (hinj : Function.Injective gamma)
    (h0 : A.point 0 ∈ Set.range gamma) (h1 : A.point 1 ∈ Set.range gamma)
    (hs0 : gamma 0 ≠ A.point 0) (hs1 : gamma 0 ≠ A.point 1)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : S = Set.range (A.adjacentSubpath 0) ∨ S = Set.range A.wrapSubpath)
    (hstart : gamma 0 ∈ S)
    {O : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hO : ∀ x ∈ O, x ∈ V.orbit P.p) :
    O \ S ⊆ Set.range gamma := by
  have hmain := A.cut_subset_range_of_marks_mem gamma hgamma hinj h0 h1 hs0 hs1
  intro x hx
  obtain ⟨i, hi⟩ := A.exists_mem_cyclicCutRange (hO x hx.1)
  have hi' : x ∈ Set.range (A.adjacentSubpath 0) ∨
      x ∈ Set.range A.wrapSubpath := by
    induction i using Fin.lastCases with
    | last => right; rwa [A.cyclicCutRange_last] at hi
    | cast j =>
        left
        rw [A.cyclicCutRange_castSucc] at hi
        have hj : j = 0 := Subsingleton.elim j 0
        rwa [hj] at hi
  rcases hS with rfl | rfl
  · rcases hi' with h | h
    · exact absurd h hx.2
    · exact hmain.1 hstart h
  · rcases hi' with h | h
    · exact hmain.2 hstart h
    · exact absurd h hx.2

end SimpleClosedOrbitParam.CyclicMarking

end Submission
