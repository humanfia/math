import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.Topology.Algebra.Valued.WithVal

/-!
# Completion compatibility layer

Mathlib v4.36 turned `AbsoluteValue.Completion` from an abbreviation for
`UniformSpace.Completion (WithAbs v)` into a one-field structure, and made
`NumberField.InfinitePlace.Completion v` an abbreviation for `v.1.Completion`.

This file provides, under new names, the previous interface used throughout this
submission:

* `AbsoluteValue.UCompletion v` is the uniform completion `UniformSpace.Completion (WithAbs v)`
  (the former meaning of `v.Completion`), with its former API.
* `NumberField.InfinitePlace.UCompletion v` is `v.Completion`, with the former
  `toCompletion`/`ofCompletion` interface to `v.1.UCompletion`.
-/

set_option autoImplicit false

noncomputable section

namespace AbsoluteValue

open WithAbs

variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ)

/-- The uniform completion of a field with respect to a real absolute value. -/
abbrev UCompletion := UniformSpace.Completion (WithAbs v)

namespace UCompletion

noncomputable instance : Coe K v.UCompletion where
  coe k : v.UCompletion := ↑(toAbs v k)

section Algebra

variable {L : Type*} [Field L] [Algebra K L] (w : AbsoluteValue L ℝ) [w.LiesOver v]

/-- The `K_v`-algebra structure on `L_w` induced by `algebraMap K L`. -/
@[instance_reducible]
noncomputable def algebraOfLiesOver : Algebra v.UCompletion w.UCompletion :=
  (UniformSpace.Completion.mapRingHom (WithAbs.map v w (algebraMap K L))
    (WithAbs.isometry_map v w).continuous).toAlgebra

instance : letI := algebraOfLiesOver v w
    IsScalarTower K v.UCompletion w.UCompletion :=
  let := algebraOfLiesOver v w
  IsScalarTower.of_algebraMap_eq fun x ↦ (UniformSpace.Completion.mapRingHom_coe
    (WithAbs.isometry_map v w).continuous (WithAbs.toAbs v x)).symm

instance : letI := algebraOfLiesOver v w
    ContinuousSMul v.UCompletion w.UCompletion :=
  let := algebraOfLiesOver v w
  continuousSMul_of_algebraMap v.UCompletion w.UCompletion
    (UniformSpace.Completion.isometry_mapRingHom (WithAbs.isometry_map v w)).continuous

variable [Algebra v.UCompletion w.UCompletion] [IsScalarTower K v.UCompletion w.UCompletion]
  [ContinuousSMul v.UCompletion w.UCompletion]

open UniformSpace.Completion in
theorem algebraMap_eq : algebraMap v.UCompletion w.UCompletion =
    UniformSpace.Completion.mapRingHom (WithAbs.map v w (algebraMap K L))
      (WithAbs.isometry_map v w).continuous := by
  refine DFunLike.ext' (extension_unique ?_ ?_ ?_).symm
  · exact (uniformContinuous_coe (WithAbs w)).comp (isometry_map v w).uniformContinuous
  · exact uniformContinuous_addMonoidHom_of_continuous (continuous_algebraMap _ _)
  · exact fun _ ↦ IsScalarTower.algebraMap_apply ..

theorem algebraMap_apply (x : v.UCompletion) :
    algebraMap v.UCompletion w.UCompletion x = UniformSpace.Completion.mapRingHom
      (WithAbs.map v w (algebraMap K L)) (WithAbs.isometry_map v w).continuous x := by
  rw [algebraMap_eq]

theorem algebra_eq : ‹_› = algebraOfLiesOver v w :=
  Algebra.algebra_ext _ _ (algebraMap_apply v w)

end Algebra

variable {L : Type*} [NormedField L] [CompleteSpace L] {f : WithAbs v →+* L} {v}

/-- Local compactness of the uniform completion from an isometric embedding into a locally
compact complete normed field. -/
theorem locallyCompactSpace [LocallyCompactSpace L] (h : Isometry f) :
    LocallyCompactSpace v.UCompletion :=
  h.completion_extension.isClosedEmbedding.locallyCompactSpace

end UCompletion

end AbsoluteValue

namespace NumberField.InfinitePlace

variable {K : Type*} [Field K] (v : InfinitePlace K)

/-- The completion of a number field at an infinite place (`v.Completion`). -/
abbrev UCompletion := v.Completion

namespace UCompletion

/-- The underlying element of the uniform completion `v.1.UCompletion`. -/
def toCompletion {v : InfinitePlace K} (x : v.UCompletion) : v.1.UCompletion :=
  AbsoluteValue.Completion.toCompletion x

/-- Wrap an element of the uniform completion `v.1.UCompletion`. -/
def ofCompletion {v : InfinitePlace K} (x : v.1.UCompletion) : v.UCompletion :=
  AbsoluteValue.Completion.ofCompletion x

/-- `toCompletion` and `ofCompletion` as an equivalence. -/
def equivCompletion : v.UCompletion ≃ v.1.UCompletion where
  toFun := toCompletion
  invFun := ofCompletion
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem equivCompletion_apply (x : v.UCompletion) :
    equivCompletion v x = x.toCompletion := rfl

@[simp] theorem equivCompletion_symm_apply (x : v.1.UCompletion) :
    (equivCompletion v).symm x = ofCompletion x := rfl

/-- `toCompletion` as a ring isomorphism onto the uniform completion. -/
def equiv : v.UCompletion ≃+* v.1.UCompletion where
  toEquiv := equivCompletion v
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] theorem equiv_apply (x : v.UCompletion) : equiv v x = x.toCompletion := rfl

@[simp] lemma toCompletion_ofCompletion (x : v.1.UCompletion) :
    toCompletion (ofCompletion x : v.UCompletion) = x := rfl

@[simp] lemma ofCompletion_toCompletion (x : v.UCompletion) :
    ofCompletion x.toCompletion = x := rfl

@[simp] lemma toCompletion_zero : (0 : v.UCompletion).toCompletion = 0 := rfl

@[simp] lemma toCompletion_one : (1 : v.UCompletion).toCompletion = 1 := rfl

@[simp] lemma toCompletion_add (x y : v.UCompletion) :
    (x + y).toCompletion = x.toCompletion + y.toCompletion := rfl

@[simp] lemma toCompletion_mul (x y : v.UCompletion) :
    (x * y).toCompletion = x.toCompletion * y.toCompletion := rfl

theorem ext {v : InfinitePlace K} {x y : v.UCompletion}
    (h : x.toCompletion = y.toCompletion) : x = y :=
  (equivCompletion v).injective h

theorem ext_iff {v : InfinitePlace K} {x y : v.UCompletion} :
    x = y ↔ x.toCompletion = y.toCompletion :=
  ⟨fun h ↦ h ▸ rfl, ext⟩

theorem toCompletion_surjective : Function.Surjective (toCompletion (v := v)) :=
  (equivCompletion v).surjective

theorem ofCompletion_surjective : Function.Surjective (ofCompletion (v := v)) :=
  (equivCompletion v).symm.surjective

@[simp] lemma norm_toCompletion (x : v.UCompletion) : ‖x.toCompletion‖ = ‖x‖ := rfl

@[simp] lemma norm_ofCompletion (x : v.1.UCompletion) :
    ‖(ofCompletion x : v.UCompletion)‖ = ‖x‖ := rfl

theorem isometry_toCompletion : Isometry (toCompletion (v := v)) :=
  AbsoluteValue.Completion.isometry_toCompletion v.1

/-- `toCompletion` as an isometry equivalence onto the uniform completion. -/
def isometryEquivCompletion : v.UCompletion ≃ᵢ v.1.UCompletion where
  toEquiv := equivCompletion v
  isometry_toFun := isometry_toCompletion v

theorem continuous_toCompletion : Continuous (toCompletion (v := v)) :=
  (isometry_toCompletion v).continuous

theorem continuous_ofCompletion : Continuous (ofCompletion (v := v)) :=
  (isometryEquivCompletion v).symm.continuous

@[simp] lemma coe_toCompletion (x : WithAbs v.1) :
    toCompletion (x : v.UCompletion) = (x : v.1.UCompletion) := rfl

@[norm_cast] lemma coe_zero : ((0 : K) : v.UCompletion) = 0 :=
  ext (by simp [toCompletion])

@[norm_cast] lemma coe_one : ((1 : K) : v.UCompletion) = 1 :=
  ext (by simp [toCompletion])

@[norm_cast] lemma coe_add (x y : K) : ((x + y : K) : v.UCompletion) = ↑x + ↑y :=
  ext (by simp [toCompletion])

@[norm_cast] lemma coe_mul (x y : K) : ((x * y : K) : v.UCompletion) = ↑x * ↑y :=
  ext (by simp [toCompletion])

theorem continuous_coe : Continuous ((↑) : WithAbs v.1 → v.UCompletion) :=
  AbsoluteValue.Completion.continuous_coe v.1

theorem denseRange_coe : DenseRange ((↑) : WithAbs v.1 → v.UCompletion) :=
  AbsoluteValue.Completion.denseRange_coe v.1

/-- Induction on the completion at an infinite place. -/
@[elab_as_elim]
theorem induction_on {p : v.UCompletion → Prop} (x : v.UCompletion) (hp : IsClosed {x | p x})
    (ih : ∀ a : WithAbs v.1, p a) : p x :=
  AbsoluteValue.Completion.induction_on x hp ih

section Algebra

variable (R : Type*) [CommSemiring R] [Algebra R (WithAbs v.1)]
  [UniformContinuousConstSMul R (WithAbs v.1)]

theorem algebraMap_toCompletion (r : R) :
    (algebraMap R v.UCompletion r).toCompletion = algebraMap R v.1.UCompletion r := rfl

end Algebra

@[simp] theorem algebraMap_apply (k : K) : algebraMap K v.UCompletion k = (k : v.UCompletion) :=
  rfl

lemma norm_coe (x : WithAbs v.1) :
    ‖(x : v.UCompletion)‖ = v (WithAbs.equiv v.1 x) :=
  UniformSpace.Completion.norm_coe x

end UCompletion

end NumberField.InfinitePlace

namespace Valuation

variable {R : Type*} [Ring R] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation R Γ₀)

/-- `v.Completion` under the name used by the rewritten completion interface. -/
abbrev UCompletion := v.Completion

end Valuation
