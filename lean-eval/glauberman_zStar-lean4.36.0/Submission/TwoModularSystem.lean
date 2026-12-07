import Submission.BrauerLiftBase
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

namespace Submission

open scoped BigOperators

attribute [local instance] Fintype.ofFinite

abbrev BrauerWittRing := WittVector 2 BrauerField

noncomputable def brauerWittReduction : BrauerWittRing →+* BrauerField :=
  WittVector.constantCoeff

theorem brauerWittReduction_surjective :
    Function.Surjective brauerWittReduction :=
  WittVector.constantCoeff_surjective 2

theorem brauerWittReduction_ker :
    RingHom.ker brauerWittReduction =
      Ideal.span {(2 : BrauerWittRing)} :=
  WittVector.ker_constantCoeff

theorem brauerWittRing_complete :
    IsAdicComplete (Ideal.span {(2 : BrauerWittRing)}) BrauerWittRing :=
  WittVector.isAdicCompleteIdealSpanP

noncomputable def brauerWittGroupAlgebraReduction
    (G : Type*) [Group G] :
    MonoidAlgebra BrauerWittRing G →+*
      MonoidAlgebra BrauerField G :=
  MonoidAlgebra.mapRingHom G brauerWittReduction

theorem brauerWittGroupAlgebraReduction_surjective
    (G : Type*) [Group G] :
    Function.Surjective (brauerWittGroupAlgebraReduction G) := by
  intro x
  obtain ⟨f, hf⟩ := Finsupp.mapRange_surjective brauerWittReduction
    (map_zero brauerWittReduction) brauerWittReduction_surjective x.coeff
  refine ⟨MonoidAlgebra.ofCoeff f, ?_⟩
  apply MonoidAlgebra.coeff_injective
  exact hf

private noncomputable def brauerWittCoefficientLift
    (a : BrauerField) : BrauerWittRing := by
  classical
  exact if ha : a = 0 then 0
    else Classical.choose (brauerWittReduction_surjective a)

@[simp]
private theorem brauerWittCoefficientLift_zero :
    brauerWittCoefficientLift 0 = 0 := by
  simp [brauerWittCoefficientLift]

@[simp]
private theorem brauerWittReduction_coefficientLift (a : BrauerField) :
    brauerWittReduction (brauerWittCoefficientLift a) = a := by
  by_cases ha : a = 0
  · simp [ha]
  · simp only [brauerWittCoefficientLift, dif_neg ha]
    exact Classical.choose_spec (brauerWittReduction_surjective a)

noncomputable def brauerWittGroupAlgebraLift
    {G : Type*} [Group G] (x : MonoidAlgebra BrauerField G) :
    MonoidAlgebra BrauerWittRing G :=
  MonoidAlgebra.ofCoeff
    (x.coeff.mapRange brauerWittCoefficientLift brauerWittCoefficientLift_zero)

@[simp]
theorem brauerWittGroupAlgebraReduction_lift
    {G : Type*} [Group G] (x : MonoidAlgebra BrauerField G) :
    brauerWittGroupAlgebraReduction G (brauerWittGroupAlgebraLift x) = x := by
  ext g
  simp [brauerWittGroupAlgebraReduction, brauerWittGroupAlgebraLift,
    MonoidAlgebra.coeff_mapRingHom]

private theorem brauerWittGroupAlgebraLift_commutes_single
    {G : Type*} [Group G] (x : MonoidAlgebra BrauerField G)
    (hx : ∀ z, x * z = z * x) (g : G) (r : BrauerWittRing) :
    brauerWittGroupAlgebraLift x * MonoidAlgebra.single g r =
      MonoidAlgebra.single g r * brauerWittGroupAlgebraLift x := by
  classical
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro h
  have hxcoeff := congrArg
    (fun z : MonoidAlgebra BrauerField G ↦ z.coeff h)
    (hx (MonoidAlgebra.single g 1))
  have hxeq : x.coeff (h * g⁻¹) = x.coeff (g⁻¹ * h) := by
    simpa [
    MonoidAlgebra.coeff_mul_single_apply,
      MonoidAlgebra.coeff_single_mul_apply] using hxcoeff
  simp only [MonoidAlgebra.coeff_mul_single_apply,
    MonoidAlgebra.coeff_single_mul_apply]
  change brauerWittCoefficientLift (x.coeff (h * g⁻¹)) * r =
    r * brauerWittCoefficientLift (x.coeff (g⁻¹ * h))
  rw [hxeq, mul_comm]

theorem brauerWittGroupAlgebraLift_central
    {G : Type*} [Group G] (x : MonoidAlgebra BrauerField G)
    (hx : ∀ z, x * z = z * x) :
    ∀ z, brauerWittGroupAlgebraLift x * z =
      z * brauerWittGroupAlgebraLift x := by
  intro z
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [mul_add, add_mul, ha, hb]
  | single g r => exact brauerWittGroupAlgebraLift_commutes_single x hx g r

theorem exists_central_brauerWittGroupAlgebraLift
    {G : Type*} [Group G] (x : MonoidAlgebra BrauerField G)
    (hx : ∀ z, x * z = z * x) :
    ∃ X : MonoidAlgebra BrauerWittRing G,
      (∀ Z, X * Z = Z * X) ∧
        brauerWittGroupAlgebraReduction G X = x :=
  ⟨brauerWittGroupAlgebraLift x,
    brauerWittGroupAlgebraLift_central x hx,
    brauerWittGroupAlgebraReduction_lift x⟩

private theorem coeff_mem_of_mem_smul_top
    {G : Type*} [Group G] {J : Ideal BrauerWittRing}
    {x : MonoidAlgebra BrauerWittRing G}
    (hx : x ∈ J • (⊤ : Submodule BrauerWittRing
      (MonoidAlgebra BrauerWittRing G))) (g : G) : x.coeff g ∈ J := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr y _
    simpa using J.mul_mem_right (y.coeff g) hr
  · intro a b ha hb
    simpa using J.add_mem ha hb

private theorem mem_smul_top_of_coeff_mem
    {G : Type*} [Group G] [Finite G] {J : Ideal BrauerWittRing}
    {x : MonoidAlgebra BrauerWittRing G}
    (hx : ∀ g, x.coeff g ∈ J) :
    x ∈ J • (⊤ : Submodule BrauerWittRing
      (MonoidAlgebra BrauerWittRing G)) := by
  rw [← MonoidAlgebra.sum_coeff_single x,
    Finsupp.sum_fintype _ _ (by simp)]
  apply Submodule.sum_mem
  intro g _
  have hsmul := Submodule.smul_mem_smul (hx g)
    (show MonoidAlgebra.single g 1 ∈
      (⊤ : Submodule BrauerWittRing
        (MonoidAlgebra BrauerWittRing G)) from Submodule.mem_top)
  simpa [MonoidAlgebra.smul_single] using hsmul

private theorem mem_smul_top_iff_coeff_mem
    {G : Type*} [Group G] [Finite G] {J : Ideal BrauerWittRing}
    {x : MonoidAlgebra BrauerWittRing G} :
    x ∈ J • (⊤ : Submodule BrauerWittRing
      (MonoidAlgebra BrauerWittRing G)) ↔ ∀ g, x.coeff g ∈ J :=
  ⟨fun hx g ↦ coeff_mem_of_mem_smul_top hx g,
    mem_smul_top_of_coeff_mem⟩

private theorem mul_right_mem_smul_top
    {G : Type*} [Group G] [Finite G] {J : Ideal BrauerWittRing}
    {x : MonoidAlgebra BrauerWittRing G}
    (hx : x ∈ J • (⊤ : Submodule BrauerWittRing
      (MonoidAlgebra BrauerWittRing G)))
    (y : MonoidAlgebra BrauerWittRing G) :
    x * y ∈ J • (⊤ : Submodule BrauerWittRing
      (MonoidAlgebra BrauerWittRing G)) := by
  apply mem_smul_top_of_coeff_mem
  intro g
  rw [MonoidAlgebra.coeff_mul_apply_left,
    Finsupp.sum_fintype _ _ (by simp)]
  apply Ideal.sum_mem
  intro h _
  exact J.mul_mem_right _ (coeff_mem_of_mem_smul_top hx h)

private theorem mul_left_mem_smul_top
    {G : Type*} [Group G] [Finite G] {J : Ideal BrauerWittRing}
    (x : MonoidAlgebra BrauerWittRing G)
    {y : MonoidAlgebra BrauerWittRing G}
    (hy : y ∈ J • (⊤ : Submodule BrauerWittRing
      (MonoidAlgebra BrauerWittRing G))) :
    x * y ∈ J • (⊤ : Submodule BrauerWittRing
      (MonoidAlgebra BrauerWittRing G)) := by
  apply mem_smul_top_of_coeff_mem
  intro g
  rw [MonoidAlgebra.coeff_mul_apply_right,
    Finsupp.sum_fintype _ _ (by simp)]
  apply Ideal.sum_mem
  intro h _
  exact J.mul_mem_left _ (coeff_mem_of_mem_smul_top hy h)

private theorem mul_mem_mul_smul_top
    {G : Type*} [Group G] [Finite G] {J K : Ideal BrauerWittRing}
    {x y : MonoidAlgebra BrauerWittRing G}
    (hx : x ∈ J • (⊤ : Submodule BrauerWittRing
      (MonoidAlgebra BrauerWittRing G)))
    (hy : y ∈ K • (⊤ : Submodule BrauerWittRing
      (MonoidAlgebra BrauerWittRing G))) :
    x * y ∈ (J * K) • (⊤ : Submodule BrauerWittRing
      (MonoidAlgebra BrauerWittRing G)) := by
  apply mem_smul_top_of_coeff_mem
  intro g
  rw [MonoidAlgebra.coeff_mul_apply_left,
    Finsupp.sum_fintype _ _ (by simp)]
  apply Ideal.sum_mem
  intro h _
  exact Ideal.mul_mem_mul
    (coeff_mem_of_mem_smul_top hx h)
    (coeff_mem_of_mem_smul_top hy (h⁻¹ * g))

noncomputable instance brauerWittGroupAlgebraIsAdicComplete
    (G : Type*) [Group G] [Finite G] :
    IsAdicComplete (Ideal.span {(2 : BrauerWittRing)})
      (MonoidAlgebra BrauerWittRing G) := by
  letI : IsAdicComplete (Ideal.span {(2 : BrauerWittRing)}) BrauerWittRing :=
    brauerWittRing_complete
  let haus : IsHausdorff (Ideal.span {(2 : BrauerWittRing)})
      (MonoidAlgebra BrauerWittRing G) := ⟨by
    intro x hx
    apply MonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro g
    apply IsHausdorff.haus' (I := Ideal.span {(2 : BrauerWittRing)})
    intro n
    rw [SModEq.zero]
    simpa [Ideal.smul_top_eq_map] using
      coeff_mem_of_mem_smul_top (SModEq.zero.mp (hx n)) g⟩
  let prec : IsPrecomplete (Ideal.span {(2 : BrauerWittRing)})
      (MonoidAlgebra BrauerWittRing G) := ⟨by
    intro f hf
    have hcoeff : ∀ g : G, ∃ L : BrauerWittRing,
        ∀ n, (f n).coeff g ≡ L
          [SMOD ((Ideal.span {(2 : BrauerWittRing)}) ^ n •
            (⊤ : Submodule BrauerWittRing BrauerWittRing))] := by
      intro g
      apply IsPrecomplete.prec'
      intro m n hmn
      rw [SModEq.sub_mem]
      simpa [Ideal.smul_top_eq_map] using
        coeff_mem_of_mem_smul_top (SModEq.sub_mem.mp (hf hmn)) g
    choose L hL using hcoeff
    let l : MonoidAlgebra BrauerWittRing G :=
      MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm L)
    refine ⟨l, fun n ↦ ?_⟩
    rw [SModEq.sub_mem, mem_smul_top_iff_coeff_mem]
    intro g
    simpa [l, SModEq.sub_mem] using hL g n⟩
  letI := haus
  letI := prec
  exact IsAdicComplete.mk

private noncomputable def brauerWittIdempotentStep
    {G : Type*} [Group G] (a : MonoidAlgebra BrauerWittRing G) :=
  3 * a ^ 2 - 2 * a ^ 3

private theorem brauerWittIdempotentStep_sub
    {G : Type*} [Group G] (a : MonoidAlgebra BrauerWittRing G) :
    brauerWittIdempotentStep a - a =
      -(2 * a - 1) * (a ^ 2 - a) := by
  simp only [brauerWittIdempotentStep]
  noncomm_ring

private theorem brauerWittIdempotentStep_error
    {G : Type*} [Group G] (a : MonoidAlgebra BrauerWittRing G) :
    brauerWittIdempotentStep a ^ 2 - brauerWittIdempotentStep a =
      (a ^ 2 - a) * (a ^ 2 - a) * (4 * a ^ 2 - 4 * a - 3) := by
  simp only [brauerWittIdempotentStep]
  noncomm_ring

private theorem brauerWittIdempotentStep_central
    {G : Type*} [Group G] (a : MonoidAlgebra BrauerWittRing G)
    (ha : ∀ z, a * z = z * a) :
    ∀ z, brauerWittIdempotentStep a * z =
      z * brauerWittIdempotentStep a := by
  intro z
  exact (((Nat.cast_commute 3 z).mul_left
      ((show Commute a z from ha z).pow_left 2)).sub_left
    ((Nat.cast_commute 2 z).mul_left
      ((show Commute a z from ha z).pow_left 3))).eq

private noncomputable def brauerWittIdempotentApproximation
    {G : Type*} [Group G] (a : MonoidAlgebra BrauerWittRing G) :
    ℕ → MonoidAlgebra BrauerWittRing G
  | 0 => a
  | n + 1 => brauerWittIdempotentStep
      (brauerWittIdempotentApproximation a n)

private theorem brauerWittGroupAlgebraLift_error_mem
    {G : Type*} [Group G] [Finite G]
    (e : MonoidAlgebra BrauerField G) (he : IsIdempotentElem e) :
    brauerWittGroupAlgebraLift e ^ 2 - brauerWittGroupAlgebraLift e ∈
      Ideal.span {(2 : BrauerWittRing)} •
        (⊤ : Submodule BrauerWittRing
          (MonoidAlgebra BrauerWittRing G)) := by
  apply mem_smul_top_of_coeff_mem
  intro g
  rw [← brauerWittReduction_ker, RingHom.mem_ker]
  have hmap : brauerWittGroupAlgebraReduction G
      (brauerWittGroupAlgebraLift e ^ 2 -
        brauerWittGroupAlgebraLift e) = 0 := by
    rw [map_sub, map_pow, brauerWittGroupAlgebraReduction_lift]
    simp [pow_two, he.eq]
  have hcoeff := congrArg
    (fun x : MonoidAlgebra BrauerField G ↦ x.coeff g) hmap
  change ((MonoidAlgebra.mapRingHom G brauerWittReduction)
    (brauerWittGroupAlgebraLift e ^ 2 -
      brauerWittGroupAlgebraLift e)).coeff g = 0
  exact hcoeff

private theorem brauerWittIdempotentApproximation_central
    {G : Type*} [Group G] (a : MonoidAlgebra BrauerWittRing G)
    (ha : ∀ z, a * z = z * a) (n : ℕ) :
    ∀ z, brauerWittIdempotentApproximation a n * z =
      z * brauerWittIdempotentApproximation a n := by
  induction n with
  | zero => exact ha
  | succ n ih =>
      exact brauerWittIdempotentStep_central
        (brauerWittIdempotentApproximation a n) ih

private theorem brauerWittIdempotentApproximation_error_mem
    {G : Type*} [Group G] [Finite G]
    (a : MonoidAlgebra BrauerWittRing G)
    (ha : a ^ 2 - a ∈ Ideal.span {(2 : BrauerWittRing)} •
      (⊤ : Submodule BrauerWittRing
        (MonoidAlgebra BrauerWittRing G))) (n : ℕ) :
    brauerWittIdempotentApproximation a n ^ 2 -
        brauerWittIdempotentApproximation a n ∈
      (Ideal.span {(2 : BrauerWittRing)}) ^ (2 ^ n) •
        (⊤ : Submodule BrauerWittRing
          (MonoidAlgebra BrauerWittRing G)) := by
  induction n with
  | zero => simpa [brauerWittIdempotentApproximation] using ha
  | succ n ih =>
      rw [brauerWittIdempotentApproximation,
        brauerWittIdempotentStep_error]
      have hsquare := mul_mem_mul_smul_top ih ih
      have hproduct := mul_right_mem_smul_top hsquare
        (4 * brauerWittIdempotentApproximation a n ^ 2 -
          4 * brauerWittIdempotentApproximation a n - 3)
      simpa [pow_succ, Nat.mul_comm, two_mul, ← pow_add] using hproduct

private theorem brauerWittIdempotentApproximation_step_mem
    {G : Type*} [Group G] [Finite G]
    (a : MonoidAlgebra BrauerWittRing G)
    (ha : a ^ 2 - a ∈ Ideal.span {(2 : BrauerWittRing)} •
      (⊤ : Submodule BrauerWittRing
        (MonoidAlgebra BrauerWittRing G))) (n : ℕ) :
    brauerWittIdempotentApproximation a (n + 1) -
        brauerWittIdempotentApproximation a n ∈
      (Ideal.span {(2 : BrauerWittRing)}) ^ (2 ^ n) •
        (⊤ : Submodule BrauerWittRing
          (MonoidAlgebra BrauerWittRing G)) := by
  rw [brauerWittIdempotentApproximation,
    brauerWittIdempotentStep_sub]
  exact mul_left_mem_smul_top _
    (brauerWittIdempotentApproximation_error_mem a ha n)

private theorem nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      have hpos : 0 < 2 ^ n := pow_pos (by omega) n
      omega

private theorem brauerWittIdempotentApproximation_step_smod
    {G : Type*} [Group G] [Finite G]
    (a : MonoidAlgebra BrauerWittRing G)
    (ha : a ^ 2 - a ∈ Ideal.span {(2 : BrauerWittRing)} •
      (⊤ : Submodule BrauerWittRing
        (MonoidAlgebra BrauerWittRing G))) (n : ℕ) :
    brauerWittIdempotentApproximation a n ≡
      brauerWittIdempotentApproximation a (n + 1)
        [SMOD (Ideal.span {(2 : BrauerWittRing)}) ^ n •
          (⊤ : Submodule BrauerWittRing
            (MonoidAlgebra BrauerWittRing G))] := by
  rw [SModEq.sub_mem]
  have hstep := brauerWittIdempotentApproximation_step_mem a ha n
  have hneg : brauerWittIdempotentApproximation a n -
      brauerWittIdempotentApproximation a (n + 1) ∈
      (Ideal.span {(2 : BrauerWittRing)}) ^ (2 ^ n) •
        (⊤ : Submodule BrauerWittRing
          (MonoidAlgebra BrauerWittRing G)) := by
    simpa [neg_sub] using
      ((Ideal.span {(2 : BrauerWittRing)}) ^ (2 ^ n) •
        (⊤ : Submodule BrauerWittRing
          (MonoidAlgebra BrauerWittRing G))).neg_mem hstep
  exact Submodule.smul_mono
    (Ideal.pow_le_pow_right (nat_le_two_pow n)) le_rfl hneg

private theorem brauerWittIdempotentApproximation_cauchy
    {G : Type*} [Group G] [Finite G]
    (a : MonoidAlgebra BrauerWittRing G)
    (ha : a ^ 2 - a ∈ Ideal.span {(2 : BrauerWittRing)} •
      (⊤ : Submodule BrauerWittRing
        (MonoidAlgebra BrauerWittRing G))) :
    ∀ {m n : ℕ}, m ≤ n →
      brauerWittIdempotentApproximation a m ≡
        brauerWittIdempotentApproximation a n
          [SMOD (Ideal.span {(2 : BrauerWittRing)}) ^ m •
            (⊤ : Submodule BrauerWittRing
              (MonoidAlgebra BrauerWittRing G))] := by
  intro m n hmn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => simp
  | succ d ih =>
      apply ih.trans
      apply SModEq.mono
        (Submodule.smul_mono
          (Ideal.pow_le_pow_right (Nat.le_add_right m d)) le_rfl)
      exact brauerWittIdempotentApproximation_step_smod a ha (m + d)

private noncomputable def brauerWittIdempotentLimit
    {G : Type*} [Group G] [Finite G]
    (a : MonoidAlgebra BrauerWittRing G)
    (ha : a ^ 2 - a ∈ Ideal.span {(2 : BrauerWittRing)} •
      (⊤ : Submodule BrauerWittRing
        (MonoidAlgebra BrauerWittRing G))) :
    MonoidAlgebra BrauerWittRing G :=
  Classical.choose (IsPrecomplete.prec'
    (brauerWittIdempotentApproximation a)
    (brauerWittIdempotentApproximation_cauchy a ha))

private theorem brauerWittIdempotentApproximation_smod_limit
    {G : Type*} [Group G] [Finite G]
    (a : MonoidAlgebra BrauerWittRing G)
    (ha : a ^ 2 - a ∈ Ideal.span {(2 : BrauerWittRing)} •
      (⊤ : Submodule BrauerWittRing
        (MonoidAlgebra BrauerWittRing G))) (n : ℕ) :
    brauerWittIdempotentApproximation a n ≡
      brauerWittIdempotentLimit a ha
        [SMOD (Ideal.span {(2 : BrauerWittRing)}) ^ n •
          (⊤ : Submodule BrauerWittRing
            (MonoidAlgebra BrauerWittRing G))] :=
  Classical.choose_spec (IsPrecomplete.prec'
    (brauerWittIdempotentApproximation a)
    (brauerWittIdempotentApproximation_cauchy a ha)) n

private theorem brauerWittGroupAlgebraReduction_eq_of_sub_mem
    {G : Type*} [Group G] [Finite G]
    {x y : MonoidAlgebra BrauerWittRing G}
    (hxy : x - y ∈ Ideal.span {(2 : BrauerWittRing)} •
      (⊤ : Submodule BrauerWittRing
        (MonoidAlgebra BrauerWittRing G))) :
    brauerWittGroupAlgebraReduction G x =
      brauerWittGroupAlgebraReduction G y := by
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  change brauerWittReduction (x.coeff g) =
    brauerWittReduction (y.coeff g)
  have hcoeff := coeff_mem_of_mem_smul_top hxy g
  rw [← brauerWittReduction_ker, RingHom.mem_ker] at hcoeff
  simpa [map_sub, sub_eq_zero] using hcoeff

private theorem brauerWittIdempotentLimit_central
    {G : Type*} [Group G] [Finite G]
    (a : MonoidAlgebra BrauerWittRing G)
    (ha : a ^ 2 - a ∈ Ideal.span {(2 : BrauerWittRing)} •
      (⊤ : Submodule BrauerWittRing
        (MonoidAlgebra BrauerWittRing G)))
    (hcentral : ∀ z, a * z = z * a) :
    ∀ z, brauerWittIdempotentLimit a ha * z =
      z * brauerWittIdempotentLimit a ha := by
  intro z
  rw [← sub_eq_zero]
  apply IsHausdorff.haus'
    (I := Ideal.span {(2 : BrauerWittRing)})
  intro n
  rw [SModEq.zero]
  let b := brauerWittIdempotentApproximation a n
  let L := brauerWittIdempotentLimit a ha
  have hd : L - b ∈ (Ideal.span {(2 : BrauerWittRing)}) ^ n •
      (⊤ : Submodule BrauerWittRing
        (MonoidAlgebra BrauerWittRing G)) := by
    exact SModEq.sub_mem.mp
      (brauerWittIdempotentApproximation_smod_limit a ha n).symm
  have hright := mul_right_mem_smul_top hd z
  have hleft := mul_left_mem_smul_top z hd
  have hsub := ((Ideal.span {(2 : BrauerWittRing)}) ^ n •
    (⊤ : Submodule BrauerWittRing
      (MonoidAlgebra BrauerWittRing G))).sub_mem hright hleft
  have hb := brauerWittIdempotentApproximation_central
    a hcentral n z
  convert hsub using 1
  all_goals
    dsimp only [L, b]
    noncomm_ring [hb]

private theorem brauerWittIdempotentLimit_isIdempotent
    {G : Type*} [Group G] [Finite G]
    (a : MonoidAlgebra BrauerWittRing G)
    (ha : a ^ 2 - a ∈ Ideal.span {(2 : BrauerWittRing)} •
      (⊤ : Submodule BrauerWittRing
        (MonoidAlgebra BrauerWittRing G))) :
    IsIdempotentElem (brauerWittIdempotentLimit a ha) := by
  rw [IsIdempotentElem, ← sub_eq_zero, ← pow_two]
  apply IsHausdorff.haus'
    (I := Ideal.span {(2 : BrauerWittRing)})
  intro n
  rw [SModEq.zero]
  let b := brauerWittIdempotentApproximation a n
  let L := brauerWittIdempotentLimit a ha
  have hd : L - b ∈ (Ideal.span {(2 : BrauerWittRing)}) ^ n •
      (⊤ : Submodule BrauerWittRing
        (MonoidAlgebra BrauerWittRing G)) := by
    exact SModEq.sub_mem.mp
      (brauerWittIdempotentApproximation_smod_limit a ha n).symm
  have hright := mul_right_mem_smul_top hd L
  have hleft := mul_left_mem_smul_top b hd
  have hcompare := ((Ideal.span {(2 : BrauerWittRing)}) ^ n •
    (⊤ : Submodule BrauerWittRing
      (MonoidAlgebra BrauerWittRing G))).sub_mem
        (((Ideal.span {(2 : BrauerWittRing)}) ^ n •
          (⊤ : Submodule BrauerWittRing
            (MonoidAlgebra BrauerWittRing G))).add_mem hright hleft) hd
  have herrorRaw := brauerWittIdempotentApproximation_error_mem a ha n
  have herror : b ^ 2 - b ∈
      (Ideal.span {(2 : BrauerWittRing)}) ^ n •
        (⊤ : Submodule BrauerWittRing
          (MonoidAlgebra BrauerWittRing G)) := by
    apply Submodule.smul_mono
      (Ideal.pow_le_pow_right (nat_le_two_pow n)) le_rfl
    exact herrorRaw
  have hsum := ((Ideal.span {(2 : BrauerWittRing)}) ^ n •
    (⊤ : Submodule BrauerWittRing
      (MonoidAlgebra BrauerWittRing G))).add_mem hcompare herror
  convert hsum using 1
  all_goals
    dsimp only [L, b]
    noncomm_ring

private theorem brauerWittIdempotentLimit_reduction
    {G : Type*} [Group G] [Finite G]
    (a : MonoidAlgebra BrauerWittRing G)
    (ha : a ^ 2 - a ∈ Ideal.span {(2 : BrauerWittRing)} •
      (⊤ : Submodule BrauerWittRing
        (MonoidAlgebra BrauerWittRing G))) :
    brauerWittGroupAlgebraReduction G
        (brauerWittIdempotentLimit a ha) =
      brauerWittGroupAlgebraReduction G a := by
  have hlimit : brauerWittIdempotentLimit a ha -
      brauerWittIdempotentApproximation a 1 ∈
      Ideal.span {(2 : BrauerWittRing)} •
        (⊤ : Submodule BrauerWittRing
          (MonoidAlgebra BrauerWittRing G)) := by
    simpa using SModEq.sub_mem.mp
      (brauerWittIdempotentApproximation_smod_limit a ha 1).symm
  have hstep : brauerWittIdempotentApproximation a 1 - a ∈
      Ideal.span {(2 : BrauerWittRing)} •
        (⊤ : Submodule BrauerWittRing
          (MonoidAlgebra BrauerWittRing G)) := by
    simpa [brauerWittIdempotentApproximation] using
      brauerWittIdempotentApproximation_step_mem a ha 0
  apply brauerWittGroupAlgebraReduction_eq_of_sub_mem
  have hadd := (Ideal.span {(2 : BrauerWittRing)} •
    (⊤ : Submodule BrauerWittRing
      (MonoidAlgebra BrauerWittRing G))).add_mem hlimit hstep
  convert hadd using 1
  all_goals noncomm_ring

theorem exists_idempotent_brauerWittGroupAlgebraLift
    {G : Type*} [Group G] [Finite G]
    (e : MonoidAlgebra BrauerField G) (he : IsIdempotentElem e) :
    ∃ E : MonoidAlgebra BrauerWittRing G,
      IsIdempotentElem E ∧
        brauerWittGroupAlgebraReduction G E = e := by
  let a := brauerWittGroupAlgebraLift e
  have ha := brauerWittGroupAlgebraLift_error_mem e he
  refine ⟨brauerWittIdempotentLimit a ha,
    brauerWittIdempotentLimit_isIdempotent a ha, ?_⟩
  rw [brauerWittIdempotentLimit_reduction a ha]
  exact brauerWittGroupAlgebraReduction_lift e

theorem exists_central_idempotent_brauerWittGroupAlgebraLift
    {G : Type*} [Group G] [Finite G]
    (e : MonoidAlgebra BrauerField G) (he : IsIdempotentElem e)
    (hcentral : ∀ z, e * z = z * e) :
    ∃ E : MonoidAlgebra BrauerWittRing G,
      IsIdempotentElem E ∧ (∀ Z, E * Z = Z * E) ∧
        brauerWittGroupAlgebraReduction G E = e := by
  let a := brauerWittGroupAlgebraLift e
  have ha := brauerWittGroupAlgebraLift_error_mem e he
  refine ⟨brauerWittIdempotentLimit a ha,
    brauerWittIdempotentLimit_isIdempotent a ha,
    brauerWittIdempotentLimit_central a ha
      (brauerWittGroupAlgebraLift_central e hcentral), ?_⟩
  rw [brauerWittIdempotentLimit_reduction a ha]
  exact brauerWittGroupAlgebraReduction_lift e

def IsPrimitiveCentralWittIdempotent
    {G : Type*} [Group G]
    (E : MonoidAlgebra BrauerWittRing G) : Prop :=
  IsIdempotentElem E ∧ (∀ Z, E * Z = Z * E) ∧ E ≠ 0 ∧
    ∀ F, IsIdempotentElem F → (∀ Z, F * Z = Z * F) →
      F * E = F → F = 0 ∨ F = E

private theorem mem_brauerWittIdeal_smul_top_of_reduction_eq_zero
    {G : Type*} [Group G] [Finite G]
    {E : MonoidAlgebra BrauerWittRing G}
    (hE : brauerWittGroupAlgebraReduction G E = 0) :
    E ∈ Ideal.span {(2 : BrauerWittRing)} •
      (⊤ : Submodule BrauerWittRing
        (MonoidAlgebra BrauerWittRing G)) := by
  apply mem_smul_top_of_coeff_mem
  intro g
  rw [← brauerWittReduction_ker, RingHom.mem_ker]
  have hcoeff := congrArg
    (fun x : MonoidAlgebra BrauerField G ↦ x.coeff g) hE
  change brauerWittReduction (E.coeff g) = 0
  simpa [brauerWittGroupAlgebraReduction,
    MonoidAlgebra.coeff_mapRingHom] using hcoeff

private theorem idempotent_eq_zero_of_brauerWittReduction_eq_zero
    {G : Type*} [Group G] [Finite G]
    {E : MonoidAlgebra BrauerWittRing G} (hidem : IsIdempotentElem E)
    (hred : brauerWittGroupAlgebraReduction G E = 0) : E = 0 := by
  apply IsHausdorff.haus'
    (I := Ideal.span {(2 : BrauerWittRing)})
  intro n
  rw [SModEq.zero]
  have hone := mem_brauerWittIdeal_smul_top_of_reduction_eq_zero hred
  induction n with
  | zero => simp
  | succ n ih =>
      have hmul := mul_mem_mul_smul_top ih hone
      simpa [pow_succ, hidem.eq] using hmul

theorem exists_primitiveCentralWittIdempotent_lift
    {G : Type*} [Group G] [Finite G]
    (e : MonoidAlgebra BrauerField G)
    (heidem : IsIdempotentElem e) (hecentral : ∀ z, e * z = z * e)
    (hene : e ≠ 0)
    (heprimitive : ∀ f, IsIdempotentElem f →
      (∀ z, f * z = z * f) → f * e = f → f = 0 ∨ f = e) :
    ∃ E : MonoidAlgebra BrauerWittRing G,
      IsPrimitiveCentralWittIdempotent E ∧
        brauerWittGroupAlgebraReduction G E = e := by
  obtain ⟨E, hEidem, hEcentral, hEred⟩ :=
    exists_central_idempotent_brauerWittGroupAlgebraLift e heidem hecentral
  have hEne : E ≠ 0 := by
    intro hzero
    apply hene
    rw [← hEred, hzero, map_zero]
  refine ⟨E, ⟨hEidem, hEcentral, hEne, ?_⟩, hEred⟩
  intro F hFidem hFcentral hFE
  let f := brauerWittGroupAlgebraReduction G F
  have hfidem : IsIdempotentElem f := hFidem.map _
  have hfcentral : ∀ z, f * z = z * f := by
    intro z
    obtain ⟨Z, rfl⟩ := brauerWittGroupAlgebraReduction_surjective G z
    simpa [f, map_mul] using
      congrArg (brauerWittGroupAlgebraReduction G) (hFcentral Z)
  have hfe : f * e = f := by
    rw [← hEred]
    simpa [f, map_mul] using
      congrArg (brauerWittGroupAlgebraReduction G) hFE
  rcases heprimitive f hfidem hfcentral hfe with hfred | hfred
  · exact Or.inl
      (idempotent_eq_zero_of_brauerWittReduction_eq_zero hFidem hfred)
  · right
    let D := E - F
    have hEF : E * F = F := by rw [hEcentral F, hFE]
    have hDidem : IsIdempotentElem D := by
      change (E - F) * (E - F) = E - F
      noncomm_ring [hEidem.eq, hFidem.eq, hFE, hEF]
    have hDred : brauerWittGroupAlgebraReduction G D = 0 := by
      dsimp only [D]
      rw [map_sub, hEred]
      change e - f = 0
      rw [hfred, sub_self]
    have hDzero :=
      idempotent_eq_zero_of_brauerWittReduction_eq_zero hDidem hDred
    exact (sub_eq_zero.mp hDzero).symm

end Submission
