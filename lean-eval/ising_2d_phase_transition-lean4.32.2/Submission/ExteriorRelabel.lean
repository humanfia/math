import Submission.PfaffianSquare

open scoped BigOperators

namespace Submission.ExteriorRelabel

open ExteriorAlgebra
open Submission.ExteriorPfaffian Submission.PfaffianDet

variable {α β : Type*}
  [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]

/-- Relabel coordinate functions along an equivalence of their index types. -/
noncomputable def coordinateRelabel (e : α ≃ β) :
    Coordinate α →ₗ[ℝ] Coordinate β where
  toFun v j := v (e.symm j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coordinateRelabel_coordinateBasis
    (e : α ≃ β) (i : α) :
    coordinateRelabel e (coordinateBasis i) =
      coordinateBasis (e i) := by
  classical
  ext j
  by_cases h : j = e i
  · subst j
    simp [coordinateRelabel, coordinateBasis]
  · have hsymm : e.symm j ≠ i := by
      intro h'
      apply h
      rw [← e.apply_symm_apply j, h']
    simp [coordinateRelabel, coordinateBasis, h, hsymm]

@[simp]
theorem map_coordinateRelabel_edgeWedge
    (e : α ≃ β) (i j : α) :
    ExteriorAlgebra.map (coordinateRelabel e) (edgeWedge i j) =
      edgeWedge (e i) (e j) := by
  rw [edgeWedge, edgeWedge, map_mul,
    ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι,
    coordinateRelabel_coordinateBasis,
    coordinateRelabel_coordinateBasis]

theorem map_coordinateRelabel_skewTwoForm
    (e : α ≃ β) (A : Matrix α α ℝ) :
    ExteriorAlgebra.map (coordinateRelabel e) (skewTwoForm A) =
      skewTwoForm (Matrix.reindex e e A) := by
  classical
  rw [skewTwoForm, skewTwoForm, map_smul]
  simp_rw [map_sum, map_smul, map_coordinateRelabel_edgeWedge]
  congr 1
  have hinner (i : α) :
      (∑ j : α, A i j • edgeWedge (e i) (e j)) =
        ∑ y : β, A i (e.symm y) • edgeWedge (e i) y := by
    simpa using
      (Equiv.sum_comp e (fun y : β =>
        A i (e.symm y) • edgeWedge (e i) y))
  calc
    (∑ i : α, ∑ j : α, A i j • edgeWedge (e i) (e j)) =
        ∑ i : α, ∑ y : β,
          A i (e.symm y) • edgeWedge (e i) y := by
      apply Finset.sum_congr rfl
      intro i _
      exact hinner i
    _ = ∑ x : β, ∑ y : β,
          A (e.symm x) (e.symm y) • edgeWedge x y := by
      simpa using
        (Equiv.sum_comp e (fun x : β => ∑ y : β,
          A (e.symm x) (e.symm y) • edgeWedge x y))
    _ = ∑ x : β, ∑ y : β,
          Matrix.reindex e e A x y • edgeWedge x y := by
      rfl

theorem topCoefficient_map_wedgeBasis_sq
    (e : α ≃ β) (hcard : Fintype.card α = Fintype.card β) :
    topCoefficient
        (ExteriorAlgebra.map (coordinateRelabel e)
          (wedgeBasis (α := α) Finset.univ)) ^ 2 = 1 := by
  classical
  let enumα : Fin (Fintype.card α) ≃ β :=
    (topIndexEquiv (α := α)).trans e
  have hmapα :
      ExteriorAlgebra.map (coordinateRelabel e)
          (wedgeBasis (α := α) Finset.univ) =
        ExteriorAlgebra.ιMulti ℝ (Fintype.card α)
          (coordinateBasis ∘ enumα) := by
    rw [wedgeBasis]
    change ExteriorAlgebra.map (coordinateRelabel e)
        (coordinateBasis.ExteriorAlgebra
          (topPowerset (α := α))) = _
    rw [ExteriorAlgebra.basis_apply_powersetCard]
    change ExteriorAlgebra.map (coordinateRelabel e)
        (ExteriorAlgebra.ιMulti ℝ (Fintype.card α)
          (coordinateBasis ∘ topIndex)) = _
    rw [ExteriorAlgebra.map_apply_ιMulti]
    congr 1
    funext i
    change coordinateRelabel e (coordinateBasis (topIndex i)) =
      coordinateBasis (e (topIndex i))
    exact coordinateRelabel_coordinateBasis e (topIndex i)
  rw [hmapα]
  have hsquare (n : ℕ) (enum : Fin n ≃ β)
      (hn : n = Fintype.card β) :
      topCoefficient
          (ExteriorAlgebra.ιMulti ℝ n
            (coordinateBasis ∘ enum)) ^ 2 = 1 := by
    subst n
    exact topCoefficient_ιMulti_equiv_sq enum
  exact hsquare (Fintype.card α) enumα hcard

theorem topCoefficient_map_coordinateRelabel_sq
    (e : α ≃ β) (hcard : Fintype.card α = Fintype.card β)
    (x : ExteriorAlgebra ℝ (Coordinate α))
    (hx : x ∈ (⋀[ℝ]^(Fintype.card α) (Coordinate α))) :
    topCoefficient
        (ExteriorAlgebra.map (coordinateRelabel e) x) ^ 2 =
      topCoefficient x ^ 2 := by
  let xTop : ⋀[ℝ]^(Fintype.card α) (Coordinate α) := ⟨x, hx⟩
  have hxTop := congrArg Subtype.val (topExterior_eq_smul_basis xTop)
  simp only [Submodule.coe_smul] at hxTop
  change x =
      topExteriorCoefficient xTop •
        (((coordinateBasis (α := α)).exteriorPower
          (Fintype.card α) (topPowerset (α := α)) :
            ⋀[ℝ]^(Fintype.card α) (Coordinate α)) :
          ExteriorAlgebra ℝ (Coordinate α)) at hxTop
  rw [exteriorPower.basis_apply,
    exteriorPower.ιMulti_family_apply_coe] at hxTop
  rw [topExteriorCoefficient_eq_topCoefficient,
    ← ExteriorAlgebra.basis_apply_powersetCard] at hxTop
  have hxExpansion :
      x = topCoefficient x •
        wedgeBasis (α := α) Finset.univ := by
    simpa [xTop, wedgeBasis, topPowerset] using hxTop
  calc
    topCoefficient
          (ExteriorAlgebra.map (coordinateRelabel e) x) ^ 2 =
        topCoefficient
          (ExteriorAlgebra.map (coordinateRelabel e)
            (topCoefficient x •
              wedgeBasis (α := α) Finset.univ)) ^ 2 := by
          rw [← hxExpansion]
    _ = topCoefficient x ^ 2 := by
      rw [map_smul, topCoefficient_smul, mul_pow,
        topCoefficient_map_wedgeBasis_sq e hcard, mul_one]

theorem skewPfaffian_reindex_equiv_sq
    (n : ℕ)
    (hα : Fintype.card α = 2 * n)
    (hβ : Fintype.card β = 2 * n)
    (e : α ≃ β) (A : Matrix α α ℝ) :
    skewPfaffian n hβ (Matrix.reindex e e A) ^ 2 =
      skewPfaffian n hα A ^ 2 := by
  have hcoeff :=
    topCoefficient_map_coordinateRelabel_sq e (hα.trans hβ.symm)
      (skewTwoForm A ^ n) (by
        rw [hα]
        exact skewTwoForm_pow_mem A n)
  rw [map_pow, map_coordinateRelabel_skewTwoForm] at hcoeff
  rw [skewPfaffian, skewPfaffian,
    topExteriorCoefficient_eq_topCoefficient,
    topExteriorCoefficient_eq_topCoefficient,
    div_pow, div_pow]
  change
    topCoefficient (skewTwoForm (Matrix.reindex e e A) ^ n) ^ 2 /
        (n.factorial : ℝ) ^ 2 =
      topCoefficient (skewTwoForm A ^ n) ^ 2 /
        (n.factorial : ℝ) ^ 2
  rw [hcoeff]

end Submission.ExteriorRelabel
