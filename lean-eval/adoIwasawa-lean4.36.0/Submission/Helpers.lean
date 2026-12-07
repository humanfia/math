import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.Prod
import Mathlib.LinearAlgebra.Prod

namespace Submission.Helpers

universe u

variable {K L W : Type u} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup W] [Module K W]

attribute [local instance 100] LieRing.ofAssociativeRing

private def centerNilrepEnd (z : LieAlgebra.center K L) :
    Module.End K (K × LieAlgebra.center K L) where
  toFun := fun w ↦ (0, w.1 • z)
  map_add' := by
    intro x y
    ext <;> simp [add_smul]
  map_smul' := by
    intro c x
    apply Prod.ext
    · simp
    · apply Subtype.ext
      exact smul_assoc c x.1 (z : L)

private theorem centerNilrepEnd_mul (x y : LieAlgebra.center K L) :
    centerNilrepEnd x * centerNilrepEnd y = 0 := by
  ext w <;> simp [centerNilrepEnd, Module.End.mul_eq_comp]

private def centerNilrepLinear :
    LieAlgebra.center K L →ₗ[K] Module.End K (K × LieAlgebra.center K L) where
  toFun := centerNilrepEnd
  map_add' := by
    intro x y
    ext w <;> simp [centerNilrepEnd]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro w
    apply Prod.ext
    · simp [centerNilrepEnd]
    · apply Subtype.ext
      change w.1 • (c • (x : L)) = c • (w.1 • (x : L))
      rw [smul_comm w.1 c]

/-- The standard faithful square-zero representation of the center on `K × center`. -/
def centerNilrep :
    LieAlgebra.center K L →ₗ⁅K⁆ Module.End K (K × LieAlgebra.center K L) where
  toLinearMap := centerNilrepLinear
  map_lie' := by
    intro x y
    have hxker : (x : L) ∈ LieModule.ker K L L := by
      rw [LieAlgebra.self_module_ker_eq_center]
      exact x.property
    have hlie : ⁅x, y⁆ = 0 := by
      apply Subtype.ext
      exact (LieModule.mem_ker K L L (x : L)).mp hxker (y : L)
    rw [hlie]
    change centerNilrepEnd 0 =
      centerNilrepEnd x * centerNilrepEnd y - centerNilrepEnd y * centerNilrepEnd x
    rw [centerNilrepEnd_mul, centerNilrepEnd_mul, sub_zero]
    ext w <;> simp [centerNilrepEnd]

@[simp]
theorem centerNilrep_apply (z : LieAlgebra.center K L)
    (w : K × LieAlgebra.center K L) :
    centerNilrep (K := K) (L := L) z w = (0, w.1 • z) :=
  rfl

@[simp]
theorem centerNilrep_mul (x y : LieAlgebra.center K L) :
    centerNilrep (K := K) (L := L) x * centerNilrep y = 0 :=
  centerNilrepEnd_mul x y

/-- The square-zero center representation is faithful. -/
theorem centerNilrep_injective :
    Function.Injective (centerNilrep (K := K) (L := L)) := by
  intro x y hxy
  have happly := LinearMap.congr_fun hxy ((1 : K), (0 : LieAlgebra.center K L))
  simpa [centerNilrep, centerNilrepLinear, centerNilrepEnd] using congrArg Prod.snd happly

/-- Adjoin the adjoint representation as a block-diagonal summand. -/
def adjoinAdjoint (τ : L →ₗ⁅K⁆ Module.End K W) :
    L →ₗ⁅K⁆ Module.End K (W × L) :=
  (LinearMap.prodMapAlgHom K W L).toLieHom.comp
    (τ.prod (LieAlgebra.ad K L))

/-- A representation separating the center becomes faithful after adjoining the adjoint module. -/
theorem adjoinAdjoint_injective (τ : L →ₗ⁅K⁆ Module.End K W)
    (hτ : ∀ z : L, z ∈ LieAlgebra.center K L → τ z = 0 → z = 0) :
    Function.Injective (adjoinAdjoint τ) := by
  intro x y hxy
  change (τ x).prodMap (LieAlgebra.ad K L x) =
    (τ y).prodMap (LieAlgebra.ad K L y) at hxy
  have hτxy : τ x = τ y := by
    apply LinearMap.ext
    intro w
    have happly := LinearMap.congr_fun hxy (w, 0)
    simpa using congrArg Prod.fst happly
  have hadxy : LieAlgebra.ad K L x = LieAlgebra.ad K L y := by
    apply LinearMap.ext
    intro z
    have happly := LinearMap.congr_fun hxy (0, z)
    simpa using congrArg Prod.snd happly
  have hτzero : τ (x - y) = 0 := by
    rw [map_sub, hτxy, sub_self]
  have hadzero : LieAlgebra.ad K L (x - y) = 0 := by
    rw [map_sub, hadxy, sub_self]
  have hcenter : x - y ∈ LieAlgebra.center K L := by
    rw [← LieAlgebra.self_module_ker_eq_center, LieModule.mem_ker]
    intro z
    have happly := LinearMap.congr_fun hadzero z
    simpa using happly
  exact sub_eq_zero.mp (hτ (x - y) hcenter hτzero)

end Submission.Helpers
