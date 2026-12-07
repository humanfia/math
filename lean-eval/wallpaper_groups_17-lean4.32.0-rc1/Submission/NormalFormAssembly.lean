import Submission.WallpaperNormalForm

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

/-- Determinant-image cardinality one means every normalized element has determinant one. -/
theorem normalizedPointGroup_all_det_one
    (G : CrystallographicGroup 2)
    (hcard : Nat.card (pointGroupDetHom G).range = 1) :
    ∀ A : (normalizedLinearPartHom G).range,
      normalizedIntegralPointGroupDet G A = 1 := by
  intro A
  let D := pointGroupDetHom G
  let B : (isometricLinearPartHom G).range :=
    (isometricPointGroupEquivNormalized G).symm A
  have hBA :
      isometricPointGroupEquivNormalized G B = A :=
    (isometricPointGroupEquivNormalized G).apply_symm_apply A
  obtain ⟨u, hu⟩ := Nat.card_eq_one_iff_exists.mp hcard
  let imageB : D.range := ⟨D B, ⟨B, rfl⟩⟩
  let imageOne : D.range := ⟨1, ⟨1, map_one D⟩⟩
  have himages : imageB = imageOne :=
    (hu imageB).trans (hu imageOne).symm
  have hdetB : D B = 1 :=
    congrArg Subtype.val himages
  apply (normalizedIntegralPointGroupDet_eq_one_iff G A).mpr
  rw [← hBA, isometricToNormalizedPointGroup_det G B]
  have hdetBval := congrArg Units.val hdetB
  simpa [D, pointGroupDetHom, planarLinearIsometryDet,
    LinearEquiv.coe_det] using hdetBval

/-- Powers in the determinant kernel remain powers after forgetting the subtype. -/
theorem mem_zpowers_val_of_orientation_mem_zpowers
    {G : CrystallographicGroup 2}
    {r x : normalizedIntegralOrientationPointGroup G}
    (hx : x ∈ Subgroup.zpowers r) :
    x.1 ∈ Subgroup.zpowers r.1 := by
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hx
  apply Subgroup.mem_zpowers_iff.mpr
  exact ⟨z, congrArg Subtype.val hz⟩

/-- A kernel generator generates the full point group when every determinant is one. -/
theorem full_zpowers_of_orientation_generator
    (G : CrystallographicGroup 2)
    (r : normalizedIntegralOrientationPointGroup G)
    (hr : ∀ x : normalizedIntegralOrientationPointGroup G,
      x ∈ Subgroup.zpowers r)
    (hdet :
      ∀ A : (normalizedLinearPartHom G).range,
        normalizedIntegralPointGroupDet G A = 1) :
    ∀ A : (normalizedLinearPartHom G).range,
      A ∈ Subgroup.zpowers r.1 := by
  intro A
  let x : normalizedIntegralOrientationPointGroup G := ⟨A, hdet A⟩
  exact mem_zpowers_val_of_orientation_mem_zpowers (hr x)

/-- Convert the kernel-subtype coset presentation to ambient point-group powers. -/
theorem full_dihedral_coverage
    (G : CrystallographicGroup 2)
    (r : normalizedIntegralOrientationPointGroup G)
    (hr : ∀ x : normalizedIntegralOrientationPointGroup G,
      x ∈ Subgroup.zpowers r)
    (s : (normalizedLinearPartHom G).range)
    (hs : normalizedIntegralPointGroupDet G s = -1) :
    ∀ x : (normalizedLinearPartHom G).range,
      x ∈ Subgroup.zpowers r.1 ∨
        ∃ k : (normalizedLinearPartHom G).range,
          k ∈ Subgroup.zpowers r.1 ∧ x = s * k := by
  intro x
  rcases normalizedPointGroup_cyclic_or_reflectionCoset
      G r hr s hs x with hrotation | hreflection
  · left
    obtain ⟨k, hk, rfl⟩ := hrotation
    exact mem_zpowers_val_of_orientation_mem_zpowers hk
  · right
    obtain ⟨k, hk, hx⟩ := hreflection
    exact
      ⟨k.1, mem_zpowers_val_of_orientation_mem_zpowers hk, hx⟩

/-- The normalized reflection conjugacy law in the multiplication form used by cocycles. -/
theorem normalizedPointGroup_dihedral_cocycle_relation
    (G : CrystallographicGroup 2)
    (r : normalizedIntegralOrientationPointGroup G)
    (s : (normalizedLinearPartHom G).range)
    (hs : normalizedIntegralPointGroupDet G s = -1) :
    s * r.1⁻¹ = r.1 * s := by
  have hrInv :
      normalizedIntegralPointGroupDet G r.1⁻¹ = 1 := by
    rw [map_inv, r.property, inv_one]
  have hconj :=
    normalizedPointGroup_reflection_conj G s r.1⁻¹ hs hrInv
  calc
    s * r.1⁻¹ = (s * r.1⁻¹ * s⁻¹) * s := by group
    _ = (r.1⁻¹)⁻¹ * s := by rw [hconj]
    _ = r.1 * s := by rw [inv_inv]

/--
When both the orientation kernel and determinant image have cardinality one,
the full normalized point group is trivial.
-/
theorem normalizedPointGroup_eq_one_of_both_cards_one
    (G : CrystallographicGroup 2)
    (hrotation :
      Nat.card (normalizedIntegralOrientationPointGroup G) = 1)
    (hdet : Nat.card (pointGroupDetHom G).range = 1) :
    ∀ A : (normalizedLinearPartHom G).range, A = 1 := by
  have hallDet := normalizedPointGroup_all_det_one G hdet
  obtain ⟨u, hu⟩ := Nat.card_eq_one_iff_exists.mp hrotation
  intro A
  let k : normalizedIntegralOrientationPointGroup G :=
    ⟨A, hallDet A⟩
  have hk : k = 1 := (hu k).trans (hu 1).symm
  exact congrArg Subtype.val hk

end

end Submission.Catalogue
