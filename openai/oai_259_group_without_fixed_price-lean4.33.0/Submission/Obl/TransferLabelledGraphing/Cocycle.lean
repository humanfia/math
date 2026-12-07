import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct

/-!
The cocycle used in Proposition 5.1. A homomorphism to a permutation
group is interpreted as a right action by applying the inverse.
-/

namespace Submission.Obl.TransferLabelledGraphing

variable {G V D : Type*} [Group G] [Group D]

/-- The exact right action associated to a permutation representation. -/
def rightMove (σ : G →* Equiv.Perm V) (v : V) (g : G) : V := σ g⁻¹ v

@[simp] theorem rightMove_one (σ : G →* Equiv.Perm V) (v : V) :
    rightMove σ v 1 = v := by simp [rightMove]

theorem rightMove_mul (σ : G →* Equiv.Perm V) (v : V) (g h : G) :
    rightMove σ v (g * h) = rightMove σ (rightMove σ v g) h := by
  simp [rightMove, mul_inv_rev, Equiv.Perm.mul_apply]

@[simp] theorem rightMove_inv_cancel (σ : G →* Equiv.Perm V) (v : V) (g : G) :
    rightMove σ (rightMove σ v g) g⁻¹ = v := by
  rw [← rightMove_mul, mul_inv_cancel, rightMove_one]

@[simp] theorem rightMove_inv_cancel' (σ : G →* Equiv.Perm V) (v : V) (g : G) :
    rightMove σ (rightMove σ v g⁻¹) g = v := by
  rw [← rightMove_mul, inv_mul_cancel, rightMove_one]

/-- A group-valued cocycle on an exact right action. -/
structure RightCocycle (σ : G →* Equiv.Perm V) (D : Type*) [Group D] where
  toFun : V → G → D
  map_one : ∀ v, toFun v 1 = 1
  map_mul : ∀ v g h, toFun v (g * h) = toFun v g * toFun (rightMove σ v g) h

namespace RightCocycle

scoped instance {σ : G →* Equiv.Perm V} : CoeFun (RightCocycle σ D) (fun _ => V → G → D) :=
  ⟨RightCocycle.toFun⟩

variable {σ : G →* Equiv.Perm V} (C : RightCocycle σ D)

@[simp] theorem one (v : V) : C v 1 = 1 := C.map_one v

theorem mul (v : V) (g h : G) :
    C v (g * h) = C v g * C (rightMove σ v g) h := C.map_mul v g h

theorem inv (v : V) (g : G) :
    C v g⁻¹ = (C (rightMove σ v g⁻¹) g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← C.mul, inv_mul_cancel, C.one]

/-- Labels on which the cocycle vanishes at every source form a subgroup. -/
def trivialSubgroup : Subgroup G where
  carrier := {g | ∀ v, C v g = 1}
  one_mem' := C.one
  mul_mem' := by
    intro g h hg hh v
    rw [C.mul, hg, hh, one_mul]
  inv_mem' := by
    intro g hg v
    rw [C.inv, hg, inv_one]

theorem inv_mul_eq_one_of_eq {p q : G} (h : ∀ v, C v p = C v q) (v : V) :
    C v (p⁻¹ * q) = 1 := by
  rw [C.mul, ← h, C.inv, inv_mul_cancel]

end RightCocycle

open scoped RightCocycle

/-- The permutation representation acts on coordinate functions by pullback. -/
def coordinateAction (σ : G →* Equiv.Perm V) : G →* MulAut (V → D) where
  toFun g :=
    { toFun := fun f v => f (rightMove σ v g)
      invFun := fun f v => f (rightMove σ v g⁻¹)
      left_inv := by intro f; funext v; simp
      right_inv := by intro f; funext v; simp
      map_mul' := by intros; rfl }
  map_one' := by ext f v; simp
  map_mul' g h := by ext f v; exact congrArg f (rightMove_mul σ v g h)

section FreeLift

variable {A : Type*} (σ : FreeGroup A →* Equiv.Perm V) (t : A → V → D)

/-- Lift arbitrary values on the free basis to a semidirect product. -/
def cocycleHom : FreeGroup A →* SemidirectProduct (V → D) (FreeGroup A)
    (coordinateAction σ) :=
  FreeGroup.lift (fun a => ⟨t a, FreeGroup.of a⟩)

theorem cocycleHom_right (g : FreeGroup A) : (cocycleHom σ t g).right = g := by
  have h : (SemidirectProduct.rightHom.comp (cocycleHom σ t)) =
      MonoidHom.id (FreeGroup A) := by
    apply FreeGroup.ext_hom
    intro a
    simp [cocycleHom]
  exact DFunLike.congr_fun h g

/-- Every assignment on the free basis extends to a right cocycle. -/
def liftCocycle : RightCocycle σ D where
  toFun v g := (cocycleHom σ t g).left v
  map_one v := by simp
  map_mul v g h := by
    rw [map_mul]
    change (cocycleHom σ t g).left v *
      (cocycleHom σ t h).left (rightMove σ v (cocycleHom σ t g).right) = _
    rw [cocycleHom_right]

@[simp] theorem liftCocycle_of (v : V) (a : A) :
    liftCocycle σ t v (FreeGroup.of a) = t a v := by
  simp [liftCocycle, cocycleHom]

end FreeLift

end Submission.Obl.TransferLabelledGraphing
