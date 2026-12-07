import Mathlib
namespace Submission.Lib.HeckeCotangent
namespace AugmentedCotangent
variable {k B : Type*} [Field k] [CommRing B] [Algebra k B] (ε : B →ₐ[k] k)
abbrev ideal := RingHom.ker ε.toRingHom
/-- Subtraction of the constant term, valued in the augmentation ideal. -/
def center : B →ₗ[k] ideal ε where
  toFun b := ⟨b - algebraMap k B (ε b), by
    change ε (b - algebraMap k B (ε b)) = 0
    simp⟩
  map_add' a b := Subtype.ext (by simp; abel)
  map_smul' s b := Subtype.ext (by simp [Algebra.smul_def, mul_sub])
private abbrev tangent (l : (ideal ε).Cotangent →ₗ[k] k) :=
  l ∘ₗ ((ideal ε).toCotangent.restrictScalars k) ∘ₗ center ε
private theorem tangent_mul (l : (ideal ε).Cotangent →ₗ[k] k) (a b : B) :
    tangent ε l (a*b) = ε a * tangent ε l b + ε b * tangent ε l a := by
  have h : (ideal ε).toCotangent (center ε (a*b)) =
      (ideal ε).toCotangent (ε a • center ε b + ε b • center ε a) := by
    apply (ideal ε).toCotangent_eq.mpr
    rw [pow_two]
    convert Ideal.mul_mem_mul (center ε a).property (center ε b).property using 1
    change a*b - algebraMap k B (ε (a*b)) -
      (ε a • (b - algebraMap k B (ε b)) + ε b • (a - algebraMap k B (ε a))) = _
    simp only [map_mul, Algebra.smul_def]
    change _ = (a - algebraMap k B (ε a)) * (b - algebraMap k B (ε b))
    ring
  change l ((ideal ε).toCotangent _) = _
  rw [h, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, map_add, map_smul, map_smul]
  rfl
/-- The dual-number point associated to a functional on the cotangent space. -/
def jet (l : (ideal ε).Cotangent →ₗ[k] k) : B →+* DualNumber k where
  toFun b := ⟨ε b, tangent ε l b⟩
  map_zero' := TrivSqZeroExt.ext (map_zero ε) (map_zero _)
  map_add' a b := TrivSqZeroExt.ext (map_add ε _ _) (map_add _ _ _)
  map_one' := TrivSqZeroExt.ext (map_one ε) (by
    change l ((ideal ε).toCotangent (center ε 1)) = 0
    have h : center ε 1 = 0 := Subtype.ext (by simp [center])
    simp [h])
  map_mul' a b := TrivSqZeroExt.ext (map_mul ε _ _) (by
    change tangent ε l (a*b) = ε a * tangent ε l b + tangent ε l a * ε b
    simpa only [mul_comm (tangent ε l a)] using tangent_mul ε l a b)
@[simp] theorem fst_jet (l : (ideal ε).Cotangent →ₗ[k] k) (b : B) :
    (jet ε l b).fst = ε b := rfl
@[simp] theorem snd_jet (l : (ideal ε).Cotangent →ₗ[k] k) (b : ideal ε) :
    (jet ε l b).snd = l ((ideal ε).toCotangent b) := by
  have hb : ε b = 0 := b.property
  have h : center ε b = b := Subtype.ext (by simp [center, hb])
  change l ((ideal ε).toCotangent (center ε b)) = _
  rw [h]
end AugmentedCotangent
end Submission.Lib.HeckeCotangent
