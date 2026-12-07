import Submission.PfaffianRecurrence

open scoped BigOperators

namespace Submission.PfaffianPower

open ExteriorAlgebra
open Submission.ExteriorPfaffian Submission.PfaffianBlock
open Submission.PfaffianDet Submission.PfaffianRecurrence

theorem skewTwoForm_pow_succ_eq_zero (n : ℕ)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    skewTwoForm B ^ (n + 1) = 0 := by
  have hmem := skewTwoForm_pow_mem B (n + 1)
  have hfinrank : Module.finrank ℝ
      (⋀[ℝ]^(2 * (n + 1)) (Coordinate (Fin (2 * n)))) = 0 := by
    rw [exteriorPower.finrank_eq ℝ,
      Module.finrank_fintype_fun_eq_card]
    simp only [Fintype.card_fin]
    apply Nat.choose_eq_zero_of_lt
    omega
  have hall := finrank_zero_iff_forall_zero.mp hfinrank
  let x : ⋀[ℝ]^(2 * (n + 1)) (Coordinate (Fin (2 * n))) :=
    ⟨skewTwoForm B ^ (n + 1), hmem⟩
  have hx : x = 0 := hall x
  exact congrArg Subtype.val hx

theorem tailForm_pow_succ_eq_zero (n : ℕ)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    (ExteriorAlgebra.map (tailCoordinate (2 * n)) (skewTwoForm B)) ^
        (n + 1) = 0 := by
  rw [← map_pow, skewTwoForm_pow_succ_eq_zero, map_zero]

theorem head_add_tail_pow (n : ℕ) (a : ℝ)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    (a • edgeWedge (0 : Fin (2 * n + 2)) 1 +
        ExteriorAlgebra.map (tailCoordinate (2 * n)) (skewTwoForm B)) ^
      (n + 1) =
        (n + 1 : ℝ) •
          ((a • edgeWedge (0 : Fin (2 * n + 2)) 1) *
            (ExteriorAlgebra.map (tailCoordinate (2 * n))
              (skewTwoForm B)) ^ n) := by
  let x : ExteriorAlgebra ℝ (Coordinate (Fin (2 * n + 2))) :=
    a • edgeWedge (0 : Fin (2 * n + 2)) 1
  let y : ExteriorAlgebra ℝ (Coordinate (Fin (2 * n + 2))) :=
    ExteriorAlgebra.map (tailCoordinate (2 * n)) (skewTwoForm B)
  have hcomm : Commute x y := headForm_comm_tailForm a B
  have hx : x ^ 2 = 0 := headForm_sq_zero a
  have hy : y ^ (n + 1) = 0 := tailForm_pow_succ_eq_zero n B
  change (x + y) ^ (n + 1) = (n + 1 : ℝ) • (x * y ^ n)
  rw [hcomm.add_pow]
  rw [Finset.sum_eq_single 1]
  · simp [x, y, Algebra.smul_def]
    let z : ExteriorAlgebra ℝ (Coordinate (Fin (2 * n + 2))) :=
      algebraMap ℝ (ExteriorAlgebra ℝ (Coordinate (Fin (2 * n + 2)))) a *
        edgeWedge (0 : Fin (2 * n + 2)) 1 *
          ExteriorAlgebra.map (tailCoordinate (2 * n)) (skewTwoForm B) ^ n
    simpa only [z, Nat.cast_add, Nat.cast_one] using
      (Nat.cast_comm (n + 1) z).symm
  · intro m hm hmne
    by_cases hm0 : m = 0
    · subst m
      simp [hy]
    · have hm2 : 2 ≤ m := by omega
      rw [pow_eq_zero_of_le hm2 hx, zero_mul, zero_mul]
  · simp

theorem wedgeBasis_univ_eq_ιMulti (m : ℕ) :
    wedgeBasis (α := Fin m) Finset.univ =
      ExteriorAlgebra.ιMulti ℝ m (fun i => coordinateBasis i) := by
  rw [wedgeBasis]
  rw [ExteriorAlgebra.basis_apply_ofCard
    (coordinateBasis (α := Fin m)) (univ_card m)]
  simp only [ExteriorAlgebra.ιMulti_family]
  congr 1
  funext i
  simp only [Function.comp_apply]
  rw [univPowerEnumeration m]

theorem exteriorMap_tail_wedgeBasis_univ_eq_ιMulti (m : ℕ) :
    ExteriorAlgebra.map (tailCoordinate m)
        (wedgeBasis (α := Fin m) Finset.univ) =
      ExteriorAlgebra.ιMulti ℝ m
        (fun i => coordinateBasis (tailIndex m i)) := by
  rw [wedgeBasis_univ_eq_ιMulti,
    ExteriorAlgebra.map_apply_ιMulti]
  congr 1
  funext i
  exact tailCoordinate_basis m i

theorem head_mul_tail_basis (m : ℕ) :
    edgeWedge (0 : Fin (m + 2)) 1 *
        ExteriorAlgebra.map (tailCoordinate m)
          (wedgeBasis (α := Fin m) Finset.univ) =
      wedgeBasis (α := Fin (m + 2)) Finset.univ := by
  rw [edgeWedge, exteriorMap_tail_wedgeBasis_univ_eq_ιMulti,
    wedgeBasis_univ_eq_ιMulti]
  rw [ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_succ_apply]
  simp only [Matrix.vecTail]
  rw [← mul_assoc]
  congr 1

theorem head_mul_tail_basis_topCoefficient_sq (n : ℕ) :
    topCoefficient
        (edgeWedge (0 : Fin (2 * n + 2)) 1 *
          ExteriorAlgebra.map (tailCoordinate (2 * n))
            (wedgeBasis (α := Fin (2 * n)) Finset.univ)) ^ 2 = 1 := by
  rw [head_mul_tail_basis, topCoefficient_wedgeBasis_univ]
  norm_num

theorem skewTwoForm_top_expansion (n : ℕ)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    skewTwoForm B ^ n =
      topCoefficient (skewTwoForm B ^ n) •
        wedgeBasis (α := Fin (2 * n)) Finset.univ := by
  let x : ⋀[ℝ]^(Fintype.card (Fin (2 * n)))
      (Coordinate (Fin (2 * n))) :=
    ⟨skewTwoForm B ^ n, by
      rw [Fintype.card_fin]
      exact skewTwoForm_pow_mem B n⟩
  have hx := congrArg Subtype.val (topExterior_eq_smul_basis x)
  simp only [Submodule.coe_smul] at hx
  change skewTwoForm B ^ n = topExteriorCoefficient x •
    (((coordinateBasis (α := Fin (2 * n))).exteriorPower
      (Fintype.card (Fin (2 * n))) (topPowerset (α := Fin (2 * n))) :
        ⋀[ℝ]^(Fintype.card (Fin (2 * n))) (Coordinate (Fin (2 * n)))) :
      ExteriorAlgebra ℝ (Coordinate (Fin (2 * n)))) at hx
  rw [exteriorPower.basis_apply,
    exteriorPower.ιMulti_family_apply_coe] at hx
  rw [topExteriorCoefficient_eq_topCoefficient,
    ← ExteriorAlgebra.basis_apply_powersetCard] at hx
  simpa [x, wedgeBasis, topPowerset] using hx

end Submission.PfaffianPower
