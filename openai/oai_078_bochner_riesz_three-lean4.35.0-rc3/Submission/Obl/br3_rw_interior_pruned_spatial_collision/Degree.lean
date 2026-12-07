import Mathlib
import Submission.Lib.BR3TwoSided.Basic

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision

open scoped BigOperators

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def pointCell (a : ℝ) (x : Plane) (j : Fin 2) : ℤ :=
  ⌊x j / a⌋

noncomputable def slopeCell (h : ℝ) (l : Plane) : ℤ := ⌊l 0 / h⌋

/-- Actual point cells that use a line with the specified label. -/
noncomputable def usedCells {X Y I J : Type*} [DecidableEq I] [DecidableEq J]
    (P : Finset X) (T : X → Finset Y) (q : X → I) (p : Y → J) (j : J) : Finset I :=
  (P.filter (fun x => ∃ l ∈ T x, p l = j)).image q

theorem mem_usedCells {X Y I J : Type*} [DecidableEq I] [DecidableEq J]
    (P : Finset X) (T : X → Finset Y) (q : X → I) (p : Y → J) (j : J) (i : I) :
    i ∈ usedCells P T q p j ↔ ∃ x ∈ P, ∃ l ∈ T x, p l = j ∧ q x = i := by
  classical
  constructor
  · intro hi
    obtain ⟨x, hx, hqi⟩ := Finset.mem_image.mp hi
    obtain ⟨hxP, l, hl, hpl⟩ := Finset.mem_filter.mp hx
    exact ⟨x, hxP, l, hl, hpl, hqi⟩
  · rintro ⟨x, hx, l, hl, hpl, hqi⟩
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, l, hl, hpl⟩, hqi⟩

theorem usedCells_mono {X Y I J : Type*} [DecidableEq I] [DecidableEq J]
    {P Q : Finset X} {T U : X → Finset Y} (q : X → I) (p : Y → J) (j : J)
    (hQP : Q ⊆ P) (hU : ∀ x ∈ Q, U x ⊆ T x) :
    usedCells Q U q p j ⊆ usedCells P T q p j := by
  classical
  intro i hi
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hxQ, l, hl, hlj⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_image.mpr
    ⟨x, Finset.mem_filter.mpr ⟨hQP hxQ, l, hU x hxQ hl, hlj⟩, rfl⟩

/-- Restriction preserves the raw coarse degree, without a population normalization. -/
theorem usedCells_card_le {X Y I J : Type*} [DecidableEq I] [DecidableEq J]
    {P Q : Finset X} {T U : X → Finset Y} (q : X → I) (p : Y → J) (j : J)
    (hQP : Q ⊆ P) (hU : ∀ x ∈ Q, U x ⊆ T x) :
    (usedCells Q U q p j).card ≤ (usedCells P T q p j).card :=
  Finset.card_le_card (usedCells_mono q p j hQP hU)

/-- The literal coarse degree condition in the frozen conclusion. -/
def DegreeCap (ρ e a d t : ℝ) (P : Finset Plane) (T : Plane → Finset Plane) : Prop :=
  ∀ j : Fin 2 → ℤ,
    ((usedCells P T (pointCell a) (pointCell a) j).card : ℝ) ≤
      ρ ^ (-e) * a ^ (t - d)

theorem DegreeCap.restrict {ρ e a d t : ℝ} {P Q : Finset Plane}
    {T U : Plane → Finset Plane} (h : DegreeCap ρ e a d t P T)
    (hQP : Q ⊆ P) (hU : ∀ x ∈ Q, U x ⊆ T x) :
    DegreeCap ρ e a d t Q U := by
  intro j
  exact (Nat.cast_le.mpr (usedCells_card_le _ _ j hQP hU)).trans (h j)

theorem DegreeCap.weaken {ρ e e' a d t : ℝ} {P : Finset Plane}
    {T : Plane → Finset Plane} (h : DegreeCap ρ e a d t P T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ha : 0 ≤ a) (he : e ≤ e') :
    DegreeCap ρ e' a d t P T := by
  intro j
  exact (h j).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (neg_le_neg he))
    (Real.rpow_nonneg ha _))

/-- A finite collection of group degree bounds controls the actual cells using a label.
The group of a kept incidence may depend on both the point cell and the label. -/
theorem usedCells_card_le_groups {X Y I J G : Type*}
    [DecidableEq I] [DecidableEq J] [DecidableEq G]
    (P : Finset X) (T : X → Finset Y) (q : X → I) (p : Y → J)
    (groups : Finset G) (users : G → J → Finset I) {M : ℝ}
    (hcovered : ∀ x ∈ P, ∀ l ∈ T x, ∃ g ∈ groups, q x ∈ users g (p l))
    (hbound : ∀ g ∈ groups, ∀ j, ((users g j).card : ℝ) ≤ M) (j : J) :
    ((usedCells P T q p j).card : ℝ) ≤ groups.card * M := by
  classical
  have hsub : usedCells P T q p j ⊆ groups.biUnion (fun g => users g j) := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hxP, l, hl, hlj⟩ := Finset.mem_filter.mp hx
    obtain ⟨g, hg, hxg⟩ := hcovered x hxP l hl
    exact Finset.mem_biUnion.mpr ⟨g, hg, hlj ▸ hxg⟩
  calc
    ((usedCells P T q p j).card : ℝ) ≤
        ((groups.biUnion (fun g => users g j)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ ∑ g ∈ groups, ((users g j).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ groups, M := Finset.sum_le_sum (fun g hg => hbound g hg j)
    _ = groups.card * M := by simp

end Submission.Obl.br3_rw_interior_pruned_spatial_collision
