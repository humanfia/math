import Submission.ResidueNormalization

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

/--
A torus-valued one-cocycle on the normalized point group.  Packaging the
identity and multiplication laws lets the later finite case analysis work
with residues independently of the arbitrary affine lifts used to define
them.
-/
structure NormalizedPointGroupCocycle
    (G : CrystallographicGroup 2) where
  toFun : (normalizedLinearPartHom G).range → standardTorus 2
  map_one : toFun 1 = 0
  map_mul :
    ∀ A B,
      toFun (A * B) =
        toFun A + normalizedPointGroupTorusMap G A (toFun B)

namespace NormalizedPointGroupCocycle

instance {G : CrystallographicGroup 2} :
    CoeFun (NormalizedPointGroupCocycle G)
      (fun _ => (normalizedLinearPartHom G).range → standardTorus 2) :=
  ⟨NormalizedPointGroupCocycle.toFun⟩

/-- The translation residues of a normalized crystallographic group. -/
def ofCrystallographicGroup (G : CrystallographicGroup 2) :
    NormalizedPointGroupCocycle G where
  toFun := normalizedTranslationResidue G
  map_one := normalizedTranslationResidue_one G
  map_mul := normalizedTranslationResidue_cocycle G

/-- The normalized point-group action respects multiplication. -/
theorem action_mul
    {G : CrystallographicGroup 2}
    (A B : (normalizedLinearPartHom G).range) :
    normalizedPointGroupTorusMap G (A * B) =
      (normalizedPointGroupTorusMap G A).comp
        (normalizedPointGroupTorusMap G B) := by
  apply AddMonoidHom.ext
  intro t
  obtain ⟨v, rfl⟩ :=
    QuotientAddGroup.mk'_surjective
      (standardLattice 2).toAddSubgroup t
  rfl

/-- The identity element acts identically on the normalized torus. -/
@[simp]
theorem action_one (G : CrystallographicGroup 2) :
    normalizedPointGroupTorusMap G 1 =
      AddMonoidHom.id (standardTorus 2) := by
  apply AddMonoidHom.ext
  intro t
  obtain ⟨v, rfl⟩ :=
    QuotientAddGroup.mk'_surjective
      (standardLattice 2).toAddSubgroup t
  rfl

/-- The change-of-origin term itself satisfies the cocycle identity. -/
theorem coboundary_mul
    {G : CrystallographicGroup 2}
    (c : E 2) (A B : (normalizedLinearPartHom G).range) :
    standardTorusMk 2 (c - (A * B).1 c) =
      standardTorusMk 2 (c - A.1 c) +
        normalizedPointGroupTorusMap G A
          (standardTorusMk 2 (c - B.1 c)) := by
  rw [normalizedPointGroupTorusMap_mk, ← map_add]
  apply congrArg (standardTorusMk 2)
  change
    c - A.1 (B.1 c) =
      (c - A.1 c) + A.1 (c - B.1 c)
  rw [map_sub]
  abel

/--
Changing the affine origin adds a coboundary to every translation residue.
-/
def shift {G : CrystallographicGroup 2}
    (κ : NormalizedPointGroupCocycle G) (c : E 2) :
    NormalizedPointGroupCocycle G where
  toFun A := κ A + standardTorusMk 2 (c - A.1 c)
  map_one := by
    rw [κ.map_one]
    simp
  map_mul A B := by
    rw [κ.map_mul, coboundary_mul c A B, map_add]
    abel

@[simp]
theorem shift_apply {G : CrystallographicGroup 2}
    (κ : NormalizedPointGroupCocycle G) (c : E 2)
    (A : (normalizedLinearPartHom G).range) :
    κ.shift c A = κ A + standardTorusMk 2 (c - A.1 c) :=
  rfl

/-- A zero residue remains zero on the inverse group element. -/
theorem apply_inv_eq_zero_of_apply_eq_zero
    {G : CrystallographicGroup 2}
    (κ : NormalizedPointGroupCocycle G)
    (A : (normalizedLinearPartHom G).range)
    (hA : κ A = 0) :
    κ A⁻¹ = 0 := by
  have h := κ.map_mul A⁻¹ A
  rw [inv_mul_cancel, κ.map_one, hA, map_zero, add_zero] at h
  exact h.symm

/--
When a rotation residue has been killed, the dihedral relation forces the
reflection residue to be fixed by that rotation.
-/
theorem apply_fixed_of_dihedral_relation
    {G : CrystallographicGroup 2}
    (κ : NormalizedPointGroupCocycle G)
    (r s : (normalizedLinearPartHom G).range)
    (hr : κ r = 0)
    (hdihedral : s * r⁻¹ = r * s) :
    normalizedPointGroupTorusMap G r (κ s) = κ s := by
  have hrInv := κ.apply_inv_eq_zero_of_apply_eq_zero r hr
  calc
    normalizedPointGroupTorusMap G r (κ s) =
        κ r + normalizedPointGroupTorusMap G r (κ s) := by
          rw [hr, zero_add]
    _ = κ (r * s) := (κ.map_mul r s).symm
    _ = κ (s * r⁻¹) := by rw [hdihedral]
    _ = κ s +
          normalizedPointGroupTorusMap G s (κ r⁻¹) :=
        κ.map_mul s r⁻¹
    _ = κ s := by rw [hrInv, map_zero, add_zero]

/-- The residue of an involution satisfies its reflection-square relation. -/
theorem apply_add_action_eq_zero_of_mul_self_eq_one
    {G : CrystallographicGroup 2}
    (κ : NormalizedPointGroupCocycle G)
    (s : (normalizedLinearPartHom G).range)
    (hs : s * s = 1) :
    κ s + normalizedPointGroupTorusMap G s (κ s) = 0 := by
  rw [← κ.map_mul, hs, κ.map_one]

end NormalizedPointGroupCocycle

end

end Submission.Catalogue
