import Submission.Tower.Cohomology.IntegralCoefficientBridge
import Submission.Tower.Cohomology.WingbergNumericalBridge
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.Algebra.Module.TransferInstance

/-!
# The mod-three Bockstein as a short exact sequence of vector spaces

This file packages the elementwise exactness proved in
`IntegralCoefficientSequence` into the linear short exact sequence

`0 → Hⁿ(G,ℤ)/3 → Hⁿ(G,𝑓₃) → Hⁿ⁺¹(G,ℤ)[3] → 0`

and proves the reversed dual sequence.  It contains no arithmetic duality.
-/

namespace Submission.Tower.IntegralCoefficientSequence

open CategoryTheory

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

noncomputable def modThreeCohomologyRestrictionAddEquiv (n : ℕ) :
    (ModThreeCohomology G n : Type) ≃+
      ((InhomogeneousCochains.complex 3 G).homology n : Type) :=
  (modThreeCohomologyRestrictionIso G n).toLinearEquiv.toAddEquiv

noncomputable instance modThreeCohomologyZModModule (n : ℕ) :
    Module (ZMod 3) (ModThreeCohomology G n) :=
  (modThreeCohomologyRestrictionAddEquiv G n).module (ZMod 3)

noncomputable def modThreeCohomologyRestrictionLinearEquiv (n : ℕ) :
    (ModThreeCohomology G n : Type) ≃ₗ[ZMod 3]
      ((InhomogeneousCochains.complex 3 G).homology n : Type) :=
  (modThreeCohomologyRestrictionAddEquiv G n).linearEquiv (ZMod 3)

/-- Integral cohomology modulo threefold multiples. -/
noncomputable abbrev IntegralCohomologyModThree (n : ℕ) :=
  ModN (IntegralCohomology G n) 3

/-- The subgroup of integral cohomology killed by three. -/
noncomputable def integralCohomologyThreeTorsion (n : ℕ) :
    AddSubgroup (IntegralCohomology G n) where
  carrier := {x | 3 • x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change 3 • x = 0 at hx
    change 3 • y = 0 at hy
    change 3 • (x + y) = 0
    rw [nsmul_add, hx, hy, add_zero]
  neg_mem' := by
    intro x hx
    change 3 • x = 0 at hx
    change 3 • (-x) = 0
    simpa using congrArg Neg.neg hx

noncomputable abbrev IntegralCohomologyThreeTorsion (n : ℕ) :=
  integralCohomologyThreeTorsion G n

noncomputable instance integralCohomologyThreeTorsionZModModule (n : ℕ) :
    Module (ZMod 3) (IntegralCohomologyThreeTorsion G n) :=
  AddCommGroup.zmodModule fun x ↦ by
    apply Subtype.ext
    change 3 • (x : IntegralCohomology G n) = 0
    exact x.property

/-- Reduction on integral cohomology, viewed as an additive homomorphism. -/
noncomputable def reduceOnIntegralCohomologyAddHom (n : ℕ) :
    (IntegralCohomology G n : Type) →+
      (ModThreeCohomology G n : Type) :=
  (HomologicalComplex.homologyMap (reduceModThreeHom G) n).hom.toAddHom

/-- The reduction map factors through integral cohomology modulo three. -/
noncomputable def reduceFromIntegralCohomologyModThree (n : ℕ) :
    IntegralCohomologyModThree G n →ₗ[ZMod 3]
      (ModThreeCohomology G n : Type) :=
  (ModN.liftEquiv').symm
    ⟨reduceOnIntegralCohomologyAddHom G n,
      fun _x ↦ ZModModule.char_nsmul_eq_zero 3 _⟩

@[simp]
theorem reduceFromIntegralCohomologyModThree_mkQ
    (n : ℕ) (x : IntegralCohomology G n) :
    reduceFromIntegralCohomologyModThree G n (ModN.mkQ 3 x) =
      (HomologicalComplex.homologyMap
        (reduceModThreeHom G) n).hom x :=
  rfl

/-- The Bockstein with codomain restricted to the three-torsion subgroup. -/
noncomputable def bocksteinToIntegralThreeTorsion (n : ℕ) :
    (ModThreeCohomology G n : Type) →ₗ[ZMod 3]
      IntegralCohomologyThreeTorsion G (n + 1) :=
  ({ toFun := fun y ↦ ⟨(bockstein G n).hom y, by
        exact (exists_bockstein_eq_iff_three_smul_eq_zero
          G n ((bockstein G n).hom y)).mp ⟨y, rfl⟩⟩
     map_zero' := by
       apply Subtype.ext
       exact map_zero (bockstein G n).hom
     map_add' := fun x y ↦ by
       apply Subtype.ext
       exact map_add (bockstein G n).hom x y } :
      (ModThreeCohomology G n : Type) →+
        IntegralCohomologyThreeTorsion G (n + 1)).toZModLinearMap 3

@[simp]
theorem bocksteinToIntegralThreeTorsion_coe
    (n : ℕ) (y : ModThreeCohomology G n) :
    (bocksteinToIntegralThreeTorsion G n y :
      IntegralCohomology G (n + 1)) = (bockstein G n).hom y :=
  rfl

theorem reduceFromIntegralCohomologyModThree_injective (n : ℕ) :
    Function.Injective (reduceFromIntegralCohomologyModThree G n) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  induction q using QuotientAddGroup.induction_on with
  | _ x =>
      change reduceFromIntegralCohomologyModThree G n
        (ModN.mkQ 3 x) = 0 at hq
      change ModN.mkQ 3 x = 0
      rw [reduceFromIntegralCohomologyModThree_mkQ] at hq
      obtain ⟨y, hy⟩ :=
        (reduceModThree_eq_zero_iff_three_multiple G n x).mp hq
      rw [← hy, map_nsmul]
      exact ZModModule.char_nsmul_eq_zero 3 _

theorem bocksteinToIntegralThreeTorsion_surjective (n : ℕ) :
    Function.Surjective (bocksteinToIntegralThreeTorsion G n) := by
  intro x
  obtain ⟨y, hy⟩ :=
    (exists_bockstein_eq_iff_three_smul_eq_zero G n x.1).mpr x.2
  refine ⟨y, ?_⟩
  apply Subtype.ext
  exact hy

theorem exact_reduceFromIntegralModThree_bocksteinToThreeTorsion
    (n : ℕ) :
    Function.Exact (reduceFromIntegralCohomologyModThree G n)
      (bocksteinToIntegralThreeTorsion G n) := by
  intro y
  constructor
  · intro hy
    have hy' : (bockstein G n).hom y = 0 := by
      exact congrArg Subtype.val hy
    obtain ⟨x, hx⟩ :=
      (exact_reduce_bockstein_on_cohomology G n y).mp hy'
    refine ⟨ModN.mkQ 3 x, ?_⟩
    exact hx
  · rintro ⟨q, rfl⟩
    induction q using QuotientAddGroup.induction_on with
    | _ x =>
        apply Subtype.ext
        exact (exact_reduce_bockstein_on_cohomology G n _).mpr ⟨x, rfl⟩

/-- The injection at the left of the dual Bockstein short exact sequence. -/
noncomputable def dualBocksteinFromIntegralThreeTorsion (n : ℕ) :
    Module.Dual (ZMod 3)
        (IntegralCohomologyThreeTorsion G (n + 1)) →ₗ[ZMod 3]
      Module.Dual (ZMod 3) (ModThreeCohomology G n) :=
  (bocksteinToIntegralThreeTorsion G n).dualMap

/-- The projection at the right of the dual Bockstein short exact sequence. -/
noncomputable def dualReductionToIntegralModThree (n : ℕ) :
    Module.Dual (ZMod 3) (ModThreeCohomology G n) →ₗ[ZMod 3]
      Module.Dual (ZMod 3) (IntegralCohomologyModThree G n) :=
  (reduceFromIntegralCohomologyModThree G n).dualMap

theorem dualBocksteinFromIntegralThreeTorsion_injective (n : ℕ) :
    Function.Injective (dualBocksteinFromIntegralThreeTorsion G n) :=
  LinearMap.dualMap_injective_of_surjective
    (bocksteinToIntegralThreeTorsion_surjective G n)

theorem exact_dualBockstein_dualReduction (n : ℕ) :
    Function.Exact (dualBocksteinFromIntegralThreeTorsion G n)
      (dualReductionToIntegralModThree G n) :=
  _root_.Submission.Tower.WingbergNumericalBridge.exact_dualMap_of_exact
    (reduceFromIntegralCohomologyModThree G n)
    (bocksteinToIntegralThreeTorsion G n)
    (exact_reduceFromIntegralModThree_bocksteinToThreeTorsion G n)

theorem dualReductionToIntegralModThree_surjective (n : ℕ) :
    Function.Surjective (dualReductionToIntegralModThree G n) :=
  LinearMap.dualMap_surjective_of_injective
    (reduceFromIntegralCohomologyModThree_injective G n)

end Submission.Tower.IntegralCoefficientSequence
