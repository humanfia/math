import Submission.Helpers
import Mathlib.RingTheory.Flat.Basic

open TensorProduct

namespace Submission.Helpers

section ProjectorDescent

variable {K L G W : Type} [Field K] [Field L] [Algebra K L] [Group G]
variable [AddCommGroup W] [Module K W]

/-- The range of an endomorphism commuting with a representation is a subrepresentation. -/
def rangeRepresentation (sigma : Representation K G W) (p : Module.End K W)
    (hp : ∀ g, (sigma g).comp p = p.comp (sigma g)) :
    Representation K G (LinearMap.range p) :=
  sigma.subrepresentation (LinearMap.range p) fun g ↦ by
    rintro _ ⟨w, rfl⟩
    refine ⟨sigma g w, ?_⟩
    exact (LinearMap.congr_fun (hp g) w).symm

/-- Over a field extension, the scalar extension of an endomorphism's range is the range of
the scalar-extended endomorphism. -/
theorem range_baseChange_eq (p : Module.End K W) :
    (LinearMap.range p).baseChange L = LinearMap.range (p.baseChange L) := by
  apply le_antisymm
  · rw [Submodule.baseChange_eq_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨1 ⊗ₜ[K] w, by simp⟩
  · rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c w =>
        rw [LinearMap.baseChange_tmul]
        exact Submodule.tmul_mem_baseChange_of_mem c ⟨w, rfl⟩
    | add x y hx hy => simpa using Submodule.add_mem _ hx hy

/-- Scalar extension identifies the scalar extension of a range with the range of the
scalar-extended operator. -/
noncomputable def rangeBaseChangeLinearEquiv (p : Module.End K W) :
    L ⊗[K] LinearMap.range p ≃ₗ[L] LinearMap.range (p.baseChange L) :=
  (Submodule.toBaseChange.toLinearEquiv L (LinearMap.range p)).trans
    (LinearEquiv.ofEq _ _ (range_baseChange_eq (L := L) p))

/-- The range of the scalar-extended commuting endomorphism, with its induced action. -/
def baseChangeRangeRepresentation (sigma : Representation K G W) (p : Module.End K W)
    (hp : ∀ g, (sigma g).comp p = p.comp (sigma g)) :
    Representation L G (LinearMap.range (p.baseChange L)) :=
  (baseChangeRepresentation (L := L) sigma).subrepresentation
    (LinearMap.range (p.baseChange L)) fun g ↦ by
      rintro _ ⟨x, rfl⟩
      refine ⟨(sigma g).baseChange L x, ?_⟩
      have hcomm :
          (sigma g).baseChange L ∘ₗ p.baseChange L =
            p.baseChange L ∘ₗ (sigma g).baseChange L := by
        simpa only [LinearMap.baseChange_comp] using
          congrArg (fun q : Module.End K W ↦ q.baseChange L) (hp g)
      exact (LinearMap.congr_fun hcomm x).symm

/-- Restricting to a commuting range and extending scalars commute equivariantly. -/
noncomputable def rangeBaseChangeEquiv (sigma : Representation K G W) (p : Module.End K W)
    (hp : ∀ g, (sigma g).comp p = p.comp (sigma g)) :
    (baseChangeRepresentation (L := L) (rangeRepresentation sigma p hp)).Equiv
      (baseChangeRangeRepresentation (L := L) sigma p hp) := by
  apply Representation.Equiv.mk (rangeBaseChangeLinearEquiv (L := L) p)
  intro g
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul c w =>
      apply Subtype.ext
      simp [rangeBaseChangeLinearEquiv, rangeRepresentation,
        baseChangeRangeRepresentation]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

end ProjectorDescent

section RangeDescent

variable {K L G W : Type} [Field K] [Field L] [Group G]
variable [AddCommGroup W] [Module K W]

/-- The invariant range of a base-changed commuting endomorphism descends to the range before
base change. -/
theorem baseChangeRangeRepresentation_descends (fieldMap : K →+* L)
    (sigma : Representation K G W) (p : Module.End K W)
    (hp : ∀ g, (sigma g).comp p = p.comp (sigma g)) :
    letI : Algebra K L := fieldMap.toAlgebra
    @Descends K L G (LinearMap.range (p.baseChange L)) inferInstance inferInstance
      inferInstance inferInstance inferInstance fieldMap
      (baseChangeRangeRepresentation (L := L) sigma p hp) := by
  letI : Algebra K L := fieldMap.toAlgebra
  let e := rangeBaseChangeEquiv (L := L) sigma p hp
  refine ⟨LinearMap.range p, inferInstance, inferInstance, rangeRepresentation sigma p hp,
    e.toLinearEquiv, ?_⟩
  intro g x
  exact LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) x

end RangeDescent

end Submission.Helpers
