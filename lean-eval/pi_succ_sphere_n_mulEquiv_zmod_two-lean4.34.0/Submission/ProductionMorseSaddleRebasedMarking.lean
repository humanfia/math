import Submission.ProductionMorseSaddleBandCaptureFinal

/-!
# Rebasing a cyclic marking at a marked arc

`ProductionMorseSaddleBandCaptureMerge` marks the two chart-*exterior* cyclic
cuts of the four-mark common-orbit marking as the two band subarcs.  Two of the
four cuts are affine subarcs `Set.Icc.convexComb c₀ c₁` of the intrinsic
parametrization and two are not: the wrap cut straddles the identified
endpoint.  Which pair is which depends on where the *basepoint*
`intrinsicSimpleClosedOrbitParam.curve 0` happens to sit, and nothing controls
that.  When the basepoint sits on an exterior cut, the marked subarcs can only
be *parts* of the two exterior cuts, and the complementary arcs of the band
then contain an exterior remnant, which no chart hypothesis covers.

The fix implemented here is to *rebase*: `TamedField.arcClosedOrbitParam`
builds a once-around parametrization out of any embedded orbit arc, traversing
that arc on `[0, 1/2]`.  Taking the arc to be one of the two *local* branch
segments puts the basepoint at a mark and makes the four sorted marks

```
0 = m₀ < m₁ = 1/2 < m₂ < m₃ < 1
```

so that

* cut `0` is the local segment `[0, 1/2]`,
* cut `2` is the other local segment `[m₂, m₃]`,
* cuts `1` and `3` are the two exterior cuts, and cut `3` is `[m₃, 1]` — a
  genuine affine subarc, because `m₀ = 0` leaves no prefix.

Both exterior cuts are then affine subarcs, the two complementary arcs of the
band are exactly the two local segments, and no case distinction survives.

This file proves the marking-level half of that statement, for an arbitrary
`SimpleClosedOrbitParam` whose first half traverses an embedded marked arc.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped unitInterval

namespace Submission

namespace SimpleClosedOrbitParam.CyclicMarking

variable {m : ℕ} {X : FramedLevelSet m} {V : TamedField X}
variable {P : SimpleClosedOrbitParam X V} {k : ℕ}

/-- `(0 : I) ≠ 1`. -/
theorem zero_ne_one_I : (0 : I) ≠ 1 := by
  intro h
  have := congrArg Subtype.val h
  norm_num at this

/-- `1 / 2 ≠ 1` in the unit interval. -/
theorem halfI_ne_one : (halfI : I) ≠ 1 := by
  intro h
  have := congrArg Subtype.val h
  rw [halfI_coe] at this
  norm_num at this

theorem zero_le_halfI : (0 : I) ≤ halfI := by
  show ((0 : I) : ℝ) ≤ ((halfI : I) : ℝ)
  rw [halfI_coe]
  norm_num

/-- **A parameter other than the identified endpoint is the mark of its
point.** -/
theorem mark_eq_of_curve_eq (A : P.CyclicMarking k) (i : Fin (k + 1)) {t : I}
    (ht : t ≠ 1) (h : P.curve t = A.point i) : A.mark i = t := by
  have hc : P.curve (A.mark i) = P.curve t := by rw [A.curve_mark i, ← h]
  rcases P.curve_eq_cases hc with heq | ⟨_, hb⟩ | ⟨ha, _⟩
  · exact heq
  · exact absurd hb ht
  · exact absurd ha (A.mark_ne_one i)

/-- Every mark is at least the smallest sorted mark. -/
theorem sortedMark_zero_le (A : P.CyclicMarking k) (j : Fin (k + 1)) :
    A.sortedMark 0 ≤ A.mark j := by
  have h : A.sortedMark (A.sortedLabel.symm j) = A.mark j := by
    simp [sortedMark]
  rw [← h]
  exact A.sortedMark_strictMono.monotone (Fin.zero_le _)

/-- `sortedMark` is `mark` at the sorted label. -/
theorem sortedMark_eq_mark_sortedLabel (A : P.CyclicMarking k)
    (i : Fin (k + 1)) : A.sortedMark i = A.mark (A.sortedLabel i) := rfl

end SimpleClosedOrbitParam.CyclicMarking

/-! ## The rebased four-mark structure -/

namespace SimpleClosedOrbitParam.CyclicMarking

variable {m : ℕ} {X : FramedLevelSet m} {V : TamedField X}
variable {P : SimpleClosedOrbitParam X V}

section Rebased

variable (A : P.CyclicMarking 3)
variable (psi : C(I, EuclideanSpace ℝ (Fin (m + 1))))

/-- Every parameter below `1 / 2` carries a point of the marked arc. -/
theorem curve_mem_range_of_le_halfI
    (hcurve : ∀ q : I, P.curve (Set.Icc.convexComb 0 halfI q) = psi q)
    {t : I} (ht : t ≤ halfI) : P.curve t ∈ Set.range psi := by
  have hmem : t ∈ Set.range (Set.Icc.convexComb (0 : I) halfI) := by
    rw [Path.range_subpathAux, Set.uIcc_of_le zero_le_halfI]
    exact ⟨t.property.1, ht⟩
  obtain ⟨q, hq⟩ := hmem
  exact ⟨q, by rw [← hcurve q, hq]⟩

variable {A psi}

/-- **The rebased four-mark structure.**

If the first half of the parametrization traverses the embedded marked arc
`psi`, whose two endpoints are marks and whose interior avoids every mark, then
the two smallest sorted marks are `0` and `1 / 2`, and the first cyclic cut is
exactly the range of `psi`. -/
theorem rebased_structure
    (hcurve : ∀ q : I, P.curve (Set.Icc.convexComb 0 halfI q) = psi q)
    (hinj : Injective psi) {l₀ l₁ : Fin 4}
    (h0 : psi 0 = A.point l₀) (h1 : psi 1 = A.point l₁)
    (havoid : ∀ {u : I}, u ∈ Set.Ioo 0 1 → ∀ l, psi u ≠ A.point l) :
    A.sortedMark 0 = 0 ∧ A.sortedMark 1 = halfI ∧
      A.cyclicCutRange 0 = Set.range psi := by
  classical
  have hc0 : P.curve 0 = psi 0 := by
    rw [← hcurve 0, Set.Icc.convexComb_zero]
  have hchalf : P.curve halfI = psi 1 := by
    rw [← hcurve 1, Set.Icc.convexComb_one]
  have hm0 : A.mark l₀ = 0 :=
    A.mark_eq_of_curve_eq l₀ zero_ne_one_I (hc0.trans h0)
  have hm1 : A.mark l₁ = halfI :=
    A.mark_eq_of_curve_eq l₁ halfI_ne_one (hchalf.trans h1)
  have hs0 : A.sortedMark 0 = 0 :=
    le_antisymm (by rw [← hm0]; exact A.sortedMark_zero_le l₀)
      A.zero_le_sortedMark_zero
  -- the two labels of the marked arc are distinct
  have hl01 : l₀ ≠ l₁ := by
    intro h
    have : psi 0 = psi 1 := by rw [h0, h1, h]
    exact zero_ne_one_I (hinj this)
  -- the other two marks lie strictly beyond `1 / 2`
  have hbeyond : ∀ l : Fin 4, l ≠ l₀ → l ≠ l₁ → halfI < A.mark l := by
    intro l hla hlb
    by_contra hcon
    have hle : A.mark l ≤ halfI := le_of_not_gt hcon
    obtain ⟨q, hq⟩ :=
      curve_mem_range_of_le_halfI (P := P) psi hcurve hle
    rw [A.curve_mark l] at hq
    by_cases hq0 : q = 0
    · exact hla (A.point_injective ((h0.symm.trans (hq0 ▸ hq)).symm))
    · by_cases hq1 : q = 1
      · exact hlb (A.point_injective ((h1.symm.trans (hq1 ▸ hq)).symm))
      · exact havoid ⟨lt_of_le_of_ne q.property.1 (Ne.symm hq0),
          lt_of_le_of_ne q.property.2 hq1⟩ l hq
  -- the smallest sorted label is the source of the marked arc
  have hsl0 : A.sortedLabel 0 = l₀ := by
    apply A.mark_injective
    show A.sortedMark 0 = A.mark l₀
    rw [hs0, hm0]
  -- the second smallest sorted mark is `1 / 2`
  have hs1 : A.sortedMark 1 = halfI := by
    have hle : A.sortedMark 1 ≤ halfI := by
      have hi : A.sortedMark (A.sortedLabel.symm l₁) = A.mark l₁ := by
        simp [sortedMark]
      have hne : A.sortedLabel.symm l₁ ≠ 0 := by
        intro h
        apply hl01
        rw [← hsl0, ← h, Equiv.apply_symm_apply]
      have hone : (1 : Fin 4) ≤ A.sortedLabel.symm l₁ := by
        rw [Fin.le_def]
        have hval : (A.sortedLabel.symm l₁ : ℕ) ≠ 0 := fun h =>
          hne (Fin.ext h)
        show (1 : ℕ) ≤ _
        omega
      calc A.sortedMark 1 ≤ A.sortedMark (A.sortedLabel.symm l₁) :=
            A.sortedMark_strictMono.monotone hone
        _ = halfI := by rw [hi, hm1]
    have hge : halfI ≤ A.sortedMark 1 := by
      by_cases hlab : A.sortedLabel 1 = l₁
      · show halfI ≤ A.mark (A.sortedLabel 1)
        rw [hlab, hm1]
      · have hne0 : A.sortedLabel 1 ≠ l₀ := by
          intro h
          have : (1 : Fin 4) = 0 := A.sortedLabel.injective (h.trans hsl0.symm)
          exact absurd this (by decide)
        exact le_of_lt (hbeyond _ hne0 hlab)
    exact le_antisymm hle hge
  refine ⟨hs0, hs1, ?_⟩
  -- the first cyclic cut is the marked arc
  have hidx : (0 : Fin 4) = (0 : Fin 3).castSucc := by decide
  have hidx' : (1 : Fin 4) = (0 : Fin 3).succ := by decide
  rw [hidx, A.cyclicCutRange_castSucc 0, A.range_adjacentSubpath 0, ← hidx,
    ← hidx', hs0, hs1]
  apply Set.Subset.antisymm
  · rintro x ⟨t, ht, rfl⟩
    exact curve_mem_range_of_le_halfI (P := P) psi hcurve ht.2
  · rintro x ⟨q, rfl⟩
    exact ⟨Set.Icc.convexComb 0 halfI q,
      ⟨Set.Icc.le_convexComb zero_le_halfI q,
        Set.Icc.convexComb_le zero_le_halfI q⟩, hcurve q⟩

end Rebased

end SimpleClosedOrbitParam.CyclicMarking

end Submission
