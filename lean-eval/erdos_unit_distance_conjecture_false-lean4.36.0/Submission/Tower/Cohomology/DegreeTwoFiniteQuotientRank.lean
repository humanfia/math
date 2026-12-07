import Submission.Tower.Cohomology.LocallyConstantCoefficientMap
import Submission.Tower.Cohomology.RationalFiniteQuotientDescent
import Submission.Tower.Cohomology.RationalEndpointCoordinates
import Mathlib.FieldTheory.Finiteness

/-!
# Degree-two rank from finite inflation images

Every finite family of three-torsion classes in locally constant
`H²(G, ℚ/ℤ)` descends, together with its torsion primitives, through one
finite quotient.  Consequently a uniform bound on the ranks of the images of
finite-quotient inflation bounds the global rank.  No bound on the entire
finite-stage Schur multiplier is asserted.
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace Submission.Tower.DegreeTwoFiniteQuotientRank

open LocallyConstantCochains
open LocallyConstantClassAPI
open LocallyConstantGroupPullback
open LocallyConstantCoefficientMap
open FiniteQuotientTorsionDescent
open RationalEndpointCoordinates
open RationalCoefficientSequence

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Inflation on categorical locally constant `H²(-,ℚ/ℤ)`, obtained from
the checked concrete cocycle quotient. -/
noncomputable def ratModIntInflation (N : OpenNormalSubgroup G) :
    RatModIntCohomology (G ⧸ (N : Subgroup G)) 2 →ₗ[ℤ]
      RatModIntCohomology G 2 :=
  (cohomologyLinearEquiv G RatModInt 2).toLinearMap.comp
    ((inflationTwo G (G ⧸ (N : Subgroup G)) RatModInt
      (QuotientGroup.mk' (N : Subgroup G)) QuotientGroup.continuous_mk).comp
        (cohomologyLinearEquiv
          (G ⧸ (N : Subgroup G)) RatModInt 2).symm.toLinearMap)

/-- Inflation restricted to the three-torsion endpoint, as an
`F₃`-linear map. -/
noncomputable def ratModIntThreeTorsionInflation
    (N : OpenNormalSubgroup G) :
    RatModIntCohomologyThreeTorsion (G ⧸ (N : Subgroup G)) 2 →ₗ[ZMod 3]
      RatModIntCohomologyThreeTorsion G 2 :=
  let f := ratModIntInflation G N
  let fT :
      RatModIntCohomologyThreeTorsion (G ⧸ (N : Subgroup G)) 2 →+
        RatModIntCohomologyThreeTorsion G 2 :=
    { toFun := fun x => ⟨f x.1, by
          change 3 • f x.1 = 0
          rw [← map_nsmul]
          simpa only [map_zero] using congrArg f x.2⟩
      map_zero' := by
        apply Subtype.ext
        exact map_zero f
      map_add' := fun x y => by
        apply Subtype.ext
        exact map_add f x.1 y.1 }
  fT.toZModLinearMap 3

@[simp]
theorem ratModIntThreeTorsionInflation_coe
    (N : OpenNormalSubgroup G)
    (x : RatModIntCohomologyThreeTorsion
      (G ⧸ (N : Subgroup G)) 2) :
    ((ratModIntThreeTorsionInflation G N x :
        RatModIntCohomologyThreeTorsion G 2) :
      RatModIntCohomology G 2) = ratModIntInflation G N x.1 :=
  rfl

variable {A : Type} [AddCommGroup A]

/-- A finite family of locally constant cochains, packaged as one cochain
with product coefficients. -/
noncomputable def cochainPi {I : Type} [Finite I] (n : ℕ)
    (c : I → Cochain G A n) : Cochain G (I → A) n :=
  LocallyConstant.unflip fun i => c i

@[simp]
theorem cochainPi_apply {I : Type} [Finite I] (n : ℕ)
    (c : I → Cochain G A n) (x : Fin n → G) (i : I) :
    cochainPi G n c x i = c i x :=
  rfl

/-- Product packaging preserves the degree-two cocycle condition. -/
noncomputable def cocyclePi {I : Type} [Finite I]
    (c : I → Cocycles G A 2) : Cocycles G (I → A) 2 :=
  ⟨cochainPi G 2 (fun i => (c i : Cochain G A 2)), by
    apply Cochain.ext
    intro q
    rw [show q = ![q 0, q 1, q 2] by
      ext j
      fin_cases j <;> rfl]
    funext i
    rw [d_two_apply]
    change
      (c i : Cochain G A 2) ![q 1, q 2] -
          (c i : Cochain G A 2) ![q 0 * q 1, q 2] +
          (c i : Cochain G A 2) ![q 0, q 1 * q 2] -
        (c i : Cochain G A 2) ![q 0, q 1] = 0
    have h := DFunLike.congr_fun (c i).2 ![q 0, q 1, q 2]
    change d G A 2 (c i) ![q 0, q 1, q 2] = 0 at h
    rw [d_two_apply] at h
    exact h⟩

/-- Coordinate projection recovers the original cocycle. -/
theorem cocycleMap_eval_cocyclePi {I : Type} [Finite I]
    (c : I → Cocycles G A 2) (i : I) :
    cocycleMap G (I → A) A
        (Pi.evalAddMonoidHom (fun _ : I => A) i) 2 (cocyclePi G c) = c i := by
  apply Subtype.ext
  apply Cochain.ext
  intro q
  rfl

variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Every finite family in the three-torsion of `H²(G,ℚ/ℤ)` is the
inflation of a family from one common finite quotient. -/
theorem threeTorsion_family_exists_common_finite_descent
    {I : Type} [Finite I]
    (x : I → RatModIntCohomologyThreeTorsion G 2) :
    ∃ (N : OpenNormalSubgroup G)
      (y : I → RatModIntCohomologyThreeTorsion
        (G ⧸ (N : Subgroup G)) 2),
      ∀ i, ratModIntThreeTorsionInflation G N (y i) = x i := by
  classical
  choose c b hrep hcb using fun i =>
    exists_cocycle_primitive_of_homology_nsmul_eq_zero
      G RatModInt 1 3 (x i).1 (x i).2
  let cp : Cocycles G (I → RatModInt) 2 := cocyclePi G c
  let bp : Cochain G (I → RatModInt) 1 := cochainPi G 1 b
  have hcbp : 3 • (cp : Cochain G (I → RatModInt) 2) =
      d G (I → RatModInt) 1 bp := by
    apply Cochain.ext
    intro q
    rw [show q = ![q 0, q 1] by
      ext j
      fin_cases j <;> rfl]
    funext i
    rw [d_one_apply]
    change 3 • (c i : Cochain G RatModInt 2) ![q 0, q 1] =
      (b i) ![q 1] - (b i) ![q 0 * q 1] + (b i) ![q 0]
    have h := DFunLike.congr_fun (hcb i) ![q 0, q 1]
    change 3 • (c i : Cochain G RatModInt 2) ![q 0, q 1] =
      d G RatModInt 1 (b i) ![q 0, q 1] at h
    rw [d_one_apply] at h
    exact h
  obtain ⟨D⟩ := exists_descent G (I → RatModInt) 3
    (cp : Cochain G (I → RatModInt) 2) cp.2 bp hcbp
  let Q := G ⧸ (D.N : Subgroup G)
  let projection (i : I) : (I → RatModInt) →+ RatModInt :=
    Pi.evalAddMonoidHom (fun _ : I => RatModInt) i
  let z (i : I) : Cohomology Q RatModInt 2 :=
    cohomologyMapTwo Q (I → RatModInt) RatModInt
      (projection i) D.quotientClass
  have hz (i : I) : 3 • z i = 0 := by
    change 3 • cohomologyMapTwo Q (I → RatModInt) RatModInt
      (projection i) D.quotientClass = 0
    rw [← map_nsmul, D.quotientClass_nsmul_eq_zero, map_zero]
  let y (i : I) : RatModIntCohomologyThreeTorsion Q 2 :=
    ⟨cohomologyLinearEquiv Q RatModInt 2 (z i), by
      change 3 • cohomologyLinearEquiv Q RatModInt 2 (z i) = 0
      rw [← map_nsmul, hz i, map_zero]⟩
  refine ⟨D.N, y, ?_⟩
  intro i
  apply Subtype.ext
  change ratModIntInflation G D.N
      (cohomologyLinearEquiv Q RatModInt 2 (z i)) = (x i).1
  change cohomologyLinearEquiv G RatModInt 2
      (inflationTwo G Q RatModInt D.quotientHom
        D.continuous_quotientHom
        ((cohomologyLinearEquiv Q RatModInt 2).symm
          (cohomologyLinearEquiv Q RatModInt 2 (z i)))) = (x i).1
  rw [(cohomologyLinearEquiv Q RatModInt 2).symm_apply_apply]
  calc
    cohomologyLinearEquiv G RatModInt 2
        (inflationTwo G Q RatModInt D.quotientHom
          D.continuous_quotientHom (z i)) =
      cohomologyLinearEquiv G RatModInt 2
        (cohomologyMapTwo G (I → RatModInt) RatModInt
          (projection i) (D.inflation D.quotientClass)) := by
            apply congrArg (cohomologyLinearEquiv G RatModInt 2)
            exact (cohomologyMapTwo_inflationTwo
              (G := G) (H := Q) (A := I → RatModInt)
              (B := RatModInt) D.quotientHom D.continuous_quotientHom
              (projection i) D.quotientClass).symm
    _ = cohomologyLinearEquiv G RatModInt 2
        (cohomologyMapTwo G (I → RatModInt) RatModInt
          (projection i) (classMap G (I → RatModInt) 2 cp)) := by
            rw [D.inflation_quotientClass]
    _ = cohomologyLinearEquiv G RatModInt 2
        (classMap G RatModInt 2
          (cocycleMap G (I → RatModInt) RatModInt
            (projection i) 2 cp)) := by
            rw [cohomologyMapTwo_classMap]
    _ = cohomologyLinearEquiv G RatModInt 2
        (classMap G RatModInt 2 (c i)) := by
            rw [show cocycleMap G (I → RatModInt) RatModInt
              (projection i) 2 cp = c i by
                exact cocycleMap_eval_cocyclePi G c i]
    _ = (x i).1 := hrep i

/-- A uniform bound on the ranks of the finite-quotient inflation images. -/
def FiniteQuotientDegreeTwoInflationRankBound (b : ℕ) : Prop :=
  ∀ N : OpenNormalSubgroup G,
    Module.rank (ZMod 3)
      (LinearMap.range (ratModIntThreeTorsionInflation G N)) ≤ b

/-- A uniform bound on finite inflation images passes to the global
three-torsion degree-two endpoint. -/
theorem global_threeTorsion_rank_le (b : ℕ)
    (hstage : FiniteQuotientDegreeTwoInflationRankBound G b) :
    Module.rank (ZMod 3) (RatModIntCohomologyThreeTorsion G 2) ≤ b := by
  by_contra hle
  have hlt : (b : Cardinal) <
      Module.rank (ZMod 3) (RatModIntCohomologyThreeTorsion G 2) :=
    lt_of_not_ge hle
  have hsuc : (b + 1 : ℕ) ≤
      Module.rank (ZMod 3) (RatModIntCohomologyThreeTorsion G 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      Cardinal.natCast_add_one_le_iff.mpr hlt
  obtain ⟨x, hx⟩ := (natCast_le_rank_iff).mp hsuc
  obtain ⟨N, y, hyx⟩ :=
    threeTorsion_family_exists_common_finite_descent G x
  let f := ratModIntThreeTorsionInflation G N
  let z : Fin (b + 1) → LinearMap.range f := fun i =>
    ⟨f (y i), ⟨y i, rfl⟩⟩
  have hz : LinearIndependent (ZMod 3) z := by
    apply LinearIndependent.of_comp (LinearMap.range f).subtype
    have hcomp : (LinearMap.range f).subtype ∘ z = x := by
      funext i
      exact hyx i
    rw [hcomp]
    exact hx
  have hsucStage : (b + 1 : ℕ) ≤
      Module.rank (ZMod 3) (LinearMap.range f) :=
    (natCast_le_rank_iff).mpr ⟨z, hz⟩
  have himpossible : ((b + 1 : ℕ) : Cardinal) ≤ (b : Cardinal) :=
    hsucStage.trans (hstage N)
  have himpossible' : (b : Cardinal) + 1 ≤ (b : Cardinal) := by
    simpa only [Nat.cast_add, Nat.cast_one] using himpossible
  exact (lt_irrefl (b : Cardinal))
    (Cardinal.natCast_add_one_le_iff.mp himpossible')

/-- The global endpoint is finite-dimensional under a uniform finite-image
bound. -/
theorem global_threeTorsion_finite (b : ℕ)
    (hstage : FiniteQuotientDegreeTwoInflationRankBound G b) :
    FiniteDimensional (ZMod 3)
      (RatModIntCohomologyThreeTorsion G 2) := by
  apply Module.rank_lt_aleph0_iff.mp
  exact (global_threeTorsion_rank_le G b hstage).trans_lt
    Cardinal.natCast_lt_aleph0

/-- Numerical form of the global finite-dimensional bound. -/
theorem global_threeTorsion_finrank_le (b : ℕ)
    (hstage : FiniteQuotientDegreeTwoInflationRankBound G b) :
    Module.finrank (ZMod 3)
      (RatModIntCohomologyThreeTorsion G 2) ≤ b :=
  Module.finrank_le_of_rank_le (global_threeTorsion_rank_le G b hstage)

/-- The dual degree-two endpoint has the same finite dimension and bound. -/
theorem dual_global_threeTorsion_bounds (b : ℕ)
    (hstage : FiniteQuotientDegreeTwoInflationRankBound G b) :
    FiniteDimensional (ZMod 3)
        (Module.Dual (ZMod 3)
          (RatModIntCohomologyThreeTorsion G 2)) ∧
      Module.finrank (ZMod 3)
          (Module.Dual (ZMod 3)
            (RatModIntCohomologyThreeTorsion G 2)) ≤ b := by
  letI : FiniteDimensional (ZMod 3)
      (RatModIntCohomologyThreeTorsion G 2) :=
    global_threeTorsion_finite G b hstage
  constructor
  · infer_instance
  · rw [Subspace.dual_finrank_eq]
    exact global_threeTorsion_finrank_le G b hstage

end Submission.Tower.DegreeTwoFiniteQuotientRank
