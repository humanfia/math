import Submission.FiniteGS.GeneratorRank
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-
The ordinary-H¹/augmentation-cotangent comparison follows the accepted natural proof for the
selected finite Golod--Shafarevich DAG node.  The algebraic presentation layer it connects to was
ported from the frozen mathlib-internal snapshot at commit
7235be24afd6c227b2eb49d07d6e3007c6db1863; this bridge is new for the selected theorem.
-/

namespace Submission.FiniteGS.H1Cotangent

set_option linter.style.haveILetI false

open Submission.FiniteGS.GroupAlgebra
open Submission.FiniteGS.Hilbert
open Submission.FiniteGS.GeneratorRank

variable (k G : Type) [Field k] [Group G]

noncomputable def characterExtension (chi : Additive G →+ k) :
    MonoidAlgebra k G →ₗ[k] k :=
  (Finsupp.linearCombination k (fun g => chi (Additive.ofMul g))).comp
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

@[simp]
theorem characterExtension_single (chi : Additive G →+ k) (g : G) (c : k) :
    characterExtension k G chi (MonoidAlgebra.single g c) =
      c * chi (Additive.ofMul g) := by
  simp [characterExtension, smul_eq_mul]

@[simp]
theorem characterExtension_of (chi : Additive G →+ k) (g : G) :
    characterExtension k G chi ((MonoidAlgebra.of k G) g) =
      chi (Additive.ofMul g) := by
  simp [MonoidAlgebra.of_apply]

theorem characterExtension_mul (chi : Additive G →+ k)
    (a b : MonoidAlgebra k G) :
    characterExtension k G chi (a * b) =
      augmentation k G a * characterExtension k G chi b +
        characterExtension k G chi a * augmentation k G b := by
  refine MonoidAlgebra.induction_on
    (motive := fun a => ∀ b, characterExtension k G chi (a * b) =
      augmentation k G a * characterExtension k G chi b +
        characterExtension k G chi a * augmentation k G b) a ?_ ?_ ?_ b
  · intro g b
    refine MonoidAlgebra.induction_on
      (motive := fun b => characterExtension k G chi ((MonoidAlgebra.of k G) g * b) =
        augmentation k G ((MonoidAlgebra.of k G) g) * characterExtension k G chi b +
          characterExtension k G chi ((MonoidAlgebra.of k G) g) * augmentation k G b)
      b ?_ ?_ ?_
    · intro h
      convert chi.map_add (Additive.ofMul g) (Additive.ofMul h) using 1 <;>
        simp [characterExtension, augmentation, MonoidAlgebra.of_apply,
          smul_eq_mul, add_comm]
    · intro x y hx hy
      simp only [mul_add, map_add, hx, hy]
      ring
    · intro c x hx
      simp only [mul_smul_comm, map_smul, hx]
      simp only [smul_eq_mul]
      ring
  · intro x y hx hy b
    simp only [add_mul, map_add, hx b, hy b]
    ring
  · intro c x hx b
    simp only [smul_mul_assoc, map_smul, hx b]
    simp only [smul_eq_mul]
    ring

noncomputable def characterToCotangentDual (chi : Additive G →+ k) :
    Module.Dual k (AugmentationCotangent k G) :=
  (augmentationSquareInIdeal k G).liftQ
    ((characterExtension k G chi).domRestrict (augmentationPower k G 1)) (by
      intro x hx
      rw [LinearMap.mem_ker]
      change characterExtension k G chi x.1 = 0
      change x.1 ∈ augmentationIdeal k G ^ 2 at hx
      rw [show (2 : ℕ) = 1 + 1 by omega, Submodule.pow_succ,
        Submodule.pow_one] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        change augmentation k G a = 0 at ha
        change augmentation k G b = 0 at hb
        rw [characterExtension_mul, ha, hb]
        simp
      · intro a b ha hb
        rw [map_add, ha, hb, add_zero])

@[simp]
theorem characterToCotangentDual_groupToCotangent
    (chi : Additive G →+ k) (g : G) :
    characterToCotangentDual k G chi (groupToCotangent k G g) =
      chi (Additive.ofMul g) := by
  simp [characterToCotangentDual, groupToCotangent, groupDifference,
    MonoidAlgebra.one_def]

noncomputable def cotangentDualToCharacter
    (ell : Module.Dual k (AugmentationCotangent k G)) : Additive G →+ k where
  toFun g := ell (groupToCotangent k G g.toMul)
  map_zero' := by simp
  map_add' g h := by
    change ell (groupToCotangent k G (g.toMul * h.toMul)) =
      ell (groupToCotangent k G g.toMul) + ell (groupToCotangent k G h.toMul)
    rw [groupToCotangent_mul, map_add]

noncomputable def characterCotangentEquiv :
    (Additive G →+ k) ≃ₗ[k] Module.Dual k (AugmentationCotangent k G) where
  toFun := characterToCotangentDual k G
  invFun := cotangentDualToCharacter k G
  map_add' chi psi := by
    apply LinearMap.ext_on (span_range_groupToCotangent k G)
    rintro _ ⟨g, rfl⟩
    simp
  map_smul' c chi := by
    apply LinearMap.ext_on (span_range_groupToCotangent k G)
    rintro _ ⟨g, rfl⟩
    simp
  left_inv chi := by
    ext g
    simp [cotangentDualToCharacter]
  right_inv ell := by
    apply LinearMap.ext_on (span_range_groupToCotangent k G)
    rintro _ ⟨g, rfl⟩
    simp [cotangentDualToCharacter]

theorem h1_finrank_eq_augmentationCotangent [Finite G] :
    Module.finrank k (groupCohomology.H1 (Rep.trivial k G k)) =
      Module.finrank k (AugmentationCotangent k G) := by
  calc
    Module.finrank k (groupCohomology.H1 (Rep.trivial k G k)) =
        Module.finrank k (Additive G →+ k) :=
      LinearEquiv.finrank_eq
        (groupCohomology.H1IsoOfIsTrivial (Rep.trivial k G k)).toLinearEquiv
    _ = Module.finrank k (Module.Dual k (AugmentationCotangent k G)) :=
      LinearEquiv.finrank_eq (characterCotangentEquiv k G)
    _ = Module.finrank k (AugmentationCotangent k G) :=
      Subspace.dual_finrank_eq

end Submission.FiniteGS.H1Cotangent
