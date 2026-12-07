import Submission.FiniteCatalogue

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

/-- Cardinality of the determinant image encoded by a point-group kind. -/
def PlanarPointGroupKind.determinantImageOrder
    (k : PlanarPointGroupKind) : ℕ :=
  if k.hasReflection then 2 else 1

/--
Every normalized planar crystallographic point group determines one of the
ten crystallographic cyclic/dihedral branches.
-/
theorem exists_planarPointGroupKind
    (G : CrystallographicGroup 2) :
    ∃ k : PlanarPointGroupKind,
      Nat.card (normalizedIntegralOrientationPointGroup G) =
          k.rotationOrder ∧
        Nat.card (pointGroupDetHom G).range =
          k.determinantImageOrder := by
  rcases normalizedIntegralOrientationPointGroup_card_cases G with
    h₁ | h₂ | h₃ | h₄ | h₆ <;>
    rcases pointGroupDetHom_range_card_cases G with
      hdet | hdet
  · exact ⟨.cyclicOne, h₁, hdet⟩
  · exact ⟨.dihedralOne, h₁, hdet⟩
  · exact ⟨.cyclicTwo, h₂, hdet⟩
  · exact ⟨.dihedralTwo, h₂, hdet⟩
  · exact ⟨.cyclicThree, h₃, hdet⟩
  · exact ⟨.dihedralThree, h₃, hdet⟩
  · exact ⟨.cyclicFour, h₄, hdet⟩
  · exact ⟨.dihedralFour, h₄, hdet⟩
  · exact ⟨.cyclicSix, h₆, hdet⟩
  · exact ⟨.dihedralSix, h₆, hdet⟩

/-- The two cardinal invariants determine the point-group branch uniquely. -/
theorem planarPointGroupKind_eq_of_orders
    {k l : PlanarPointGroupKind}
    (hrotation : k.rotationOrder = l.rotationOrder)
    (hdeterminant :
      k.determinantImageOrder = l.determinantImageOrder) :
    k = l := by
  cases k <;> cases l <;>
    simp_all [PlanarPointGroupKind.rotationOrder,
      PlanarPointGroupKind.determinantImageOrder,
      PlanarPointGroupKind.hasReflection]

/-- The canonical point-group branch selected by its two cardinal invariants. -/
def planarPointGroupKindOf
    (G : CrystallographicGroup 2) : PlanarPointGroupKind :=
  (exists_planarPointGroupKind G).choose

theorem planarPointGroupKindOf_rotationOrder
    (G : CrystallographicGroup 2) :
    Nat.card (normalizedIntegralOrientationPointGroup G) =
      (planarPointGroupKindOf G).rotationOrder :=
  (exists_planarPointGroupKind G).choose_spec.1

theorem planarPointGroupKindOf_determinantImageOrder
    (G : CrystallographicGroup 2) :
    Nat.card (pointGroupDetHom G).range =
      (planarPointGroupKindOf G).determinantImageOrder :=
  (exists_planarPointGroupKind G).choose_spec.2

/--
Any proposed branch with the correct two cardinal invariants is the selected
branch.
-/
theorem planarPointGroupKindOf_eq
    (G : CrystallographicGroup 2) (k : PlanarPointGroupKind)
    (hrotation :
      Nat.card (normalizedIntegralOrientationPointGroup G) =
        k.rotationOrder)
    (hdeterminant :
      Nat.card (pointGroupDetHom G).range =
        k.determinantImageOrder) :
    planarPointGroupKindOf G = k := by
  apply planarPointGroupKind_eq_of_orders
  · rw [← planarPointGroupKindOf_rotationOrder G, hrotation]
  · rw [← planarPointGroupKindOf_determinantImageOrder G, hdeterminant]

end

end Submission.Catalogue
