module

public import Poincare.Geometrization.Chapter03.CompactGH

@[expose] public section

/-!
# GC blueprint, Chapter 3: correspondences and distortion

This file formalizes MC04.  Distortion takes values in `ℝ≥0∞`, so the
definition remains meaningful for unbounded metric spaces; on the compact
spaces used by Gromov--Hausdorff theory it is finite.
-/

open Set
open scoped ENNReal NNReal

namespace Poincare.Geometrization.Chapter03

noncomputable section

/-- A correspondence between `X` and `Y` is a relation whose two coordinate
projections are surjective. -/
structure MetricCorrespondence (X Y : Type*) where
  rel : Set (X × Y)
  left_total : ∀ x : X, ∃ y : Y, (x, y) ∈ rel
  right_total : ∀ y : Y, ∃ x : X, (x, y) ∈ rel

/-- Extended distortion of an arbitrary relation between pseudometric
spaces. -/
def relationDistortion
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : Set (X × Y)) : ℝ≥0∞ :=
  ⨆ p : R, ⨆ q : R,
    ENNReal.ofReal |dist p.1.1 q.1.1 - dist p.1.2 q.1.2|

/-- Distortion of a correspondence. -/
def MetricCorrespondence.distortion
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : MetricCorrespondence X Y) : ℝ≥0∞ :=
  relationDistortion R.rel

/-- Distortion of a map, with no surjectivity requirement. -/
def mapDistortion
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : ℝ≥0∞ :=
  ⨆ x : X, ⨆ x' : X,
    ENNReal.ofReal |dist x x' - dist (f x) (f x')|

/-- The map distortion is exactly the relation distortion of its graph. -/
theorem mapDistortion_eq_relationDistortion_graph
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) :
    mapDistortion f = relationDistortion (Set.range fun x ↦ (x, f x)) := by
  apply le_antisymm
  · apply iSup_le
    intro x
    apply iSup_le
    intro x'
    let p : (Set.range fun x ↦ (x, f x)) :=
      ⟨(x, f x), Set.mem_range_self x⟩
    let q : (Set.range fun x ↦ (x, f x)) :=
      ⟨(x', f x'), Set.mem_range_self x'⟩
    exact le_iSup_of_le p (le_iSup_of_le q (by rfl))
  · apply iSup_le
    rintro ⟨_, x, rfl⟩
    apply iSup_le
    rintro ⟨_, x', rfl⟩
    exact le_iSup_of_le x (le_iSup_of_le x' (by rfl))

/-- The transpose of a correspondence is again a correspondence. -/
def MetricCorrespondence.symm
    {X Y : Type*} (R : MetricCorrespondence X Y) : MetricCorrespondence Y X where
  rel := Prod.swap '' R.rel
  left_total y := by
    obtain ⟨x, hx⟩ := R.right_total y
    exact ⟨x, ⟨(x, y), hx, rfl⟩⟩
  right_total x := by
    obtain ⟨y, hy⟩ := R.left_total x
    exact ⟨y, ⟨(x, y), hy, rfl⟩⟩

/-- Transposing a correspondence preserves its distortion. -/
theorem MetricCorrespondence.distortion_symm
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : MetricCorrespondence X Y) : R.symm.distortion = R.distortion := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨_, ⟨p, hp, rfl⟩⟩
    apply iSup_le
    rintro ⟨_, ⟨q, hq, rfl⟩⟩
    rcases p with ⟨px, py⟩
    rcases q with ⟨qx, qy⟩
    exact le_iSup_of_le ⟨(px, py), hp⟩ (le_iSup_of_le ⟨(qx, qy), hq⟩ (by
      simp only [Prod.swap_prod_mk]
      rw [abs_sub_comm]))
  · apply iSup_le
    rintro ⟨p, hp⟩
    apply iSup_le
    rintro ⟨q, hq⟩
    rcases p with ⟨px, py⟩
    rcases q with ⟨qx, qy⟩
    let p' : R.symm.rel := ⟨(py, px), ⟨(px, py), hp, rfl⟩⟩
    let q' : R.symm.rel := ⟨(qy, qx), ⟨(qx, qy), hq, rfl⟩⟩
    exact le_iSup_of_le p' (le_iSup_of_le q' (by
      simp only [p', q']
      rw [abs_sub_comm]))

end

end Poincare.Geometrization.Chapter03
