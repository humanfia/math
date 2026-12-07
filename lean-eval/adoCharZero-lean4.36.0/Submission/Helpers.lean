import Mathlib.Algebra.Lie.Abelian
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Prod

noncomputable section

namespace Submission.Helpers

universe u


variable {K L : Type u} [Field K] [LieRing L] [LieAlgebra K L]

attribute [local instance 100] LieRing.ofAssociativeRing

private def centerNilEnd (x : LieAlgebra.center K L) :
    Module.End K (K × LieAlgebra.center K L) where
  toFun p := (0, p.1 • x)
  map_add' p q := by
    ext <;> simp [add_smul]
  map_smul' c p := by
    ext <;> simp [smul_smul]

/-- The center has a faithful representation by square-zero endomorphisms. -/
def centerNilrep :
    LieAlgebra.center K L →ₗ⁅K⁆ Module.End K (K × LieAlgebra.center K L) where
  toLinearMap :=
    { toFun := centerNilEnd
      map_add' := by
        intro x y
        ext p <;> simp [centerNilEnd]
      map_smul' := by
        intro c x
        ext p <;> simp [centerNilEnd, smul_smul, mul_comm] }
  map_lie' := by
    intro x y
    apply LinearMap.ext
    intro p
    rcases p with ⟨a, z⟩
    simp [centerNilEnd, LieRing.of_associative_ring_bracket, trivial_lie_zero]

@[simp]
theorem centerNilrep_apply (x : LieAlgebra.center K L)
    (p : K × LieAlgebra.center K L) :
    centerNilrep x p = (0, p.1 • x) :=
  rfl

theorem centerNilrep_mul (x y : LieAlgebra.center K L) :
    centerNilrep x * centerNilrep y = 0 := by
  apply LinearMap.ext
  intro p
  rcases p with ⟨a, z⟩
  simp [centerNilrep, centerNilEnd, Module.End.mul_eq_comp]

theorem centerNilrep_injective :
    Function.Injective (centerNilrep :
      LieAlgebra.center K L →ₗ⁅K⁆ Module.End K (K × LieAlgebra.center K L)) := by
  intro x y h
  apply Subtype.ext
  simpa [centerNilrep, centerNilEnd] using
    LinearMap.congr_fun h (1, 0)

theorem exists_faithful_center_nilrepresentation [FiniteDimensional K L] :
    ∃ (W₀ : Type u) (_ : AddCommGroup W₀) (_ : Module K W₀)
      (_ : FiniteDimensional K W₀)
      (τ₀ : LieAlgebra.center K L →ₗ⁅K⁆ Module.End K W₀),
      Function.Injective τ₀ ∧ ∀ x y, τ₀ x * τ₀ y = 0 := by
  exact ⟨K × LieAlgebra.center K L, inferInstance, inferInstance,
    inferInstance, centerNilrep, centerNilrep_injective, centerNilrep_mul⟩

section AdjoinAdjoint

variable {W : Type u} [AddCommGroup W] [Module K W]

/-- The block-diagonal direct sum of a representation with the adjoint representation. -/
def adjoinAdjoint (τ : L →ₗ⁅K⁆ Module.End K W) :
    L →ₗ⁅K⁆ Module.End K (W × L) where
  toLinearMap :=
    { toFun := fun x ↦ (τ x).prodMap (LieAlgebra.ad K L x)
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro p
        simp
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro p
        simp }
  map_lie' := by
    intro x y
    apply LinearMap.ext
    intro p
    simp [LieRing.of_associative_ring_bracket, LinearMap.prodMap_mul]

theorem adjoinAdjoint_injective (τ : L →ₗ⁅K⁆ Module.End K W)
    (hτ : ∀ x : L, x ∈ LieAlgebra.center K L → τ x = 0 → x = 0) :
    Function.Injective (adjoinAdjoint τ) := by
  intro x y hxy
  have hz : adjoinAdjoint τ (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hτz : τ (x - y) = 0 := by
    apply LinearMap.ext
    intro w
    have hp := LinearMap.congr_fun hz (w, 0)
    simpa [adjoinAdjoint] using congrArg Prod.fst hp
  have hadz : LieAlgebra.ad K L (x - y) = 0 := by
    apply LinearMap.ext
    intro z
    have hp := LinearMap.congr_fun hz (0, z)
    simpa [adjoinAdjoint] using congrArg Prod.snd hp
  have hcenter : x - y ∈ LieAlgebra.center K L := by
    rw [← LieAlgebra.self_module_ker_eq_center,
      ← LieAlgebra.ad_ker_eq_self_module_ker, LieHom.mem_ker]
    exact hadz
  exact sub_eq_zero.mp (hτ (x - y) hcenter hτz)

end AdjoinAdjoint

end Submission.Helpers
