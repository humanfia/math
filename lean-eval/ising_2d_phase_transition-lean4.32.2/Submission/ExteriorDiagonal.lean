import Submission.ExteriorPfaffian

open scoped BigOperators

namespace Submission.ExteriorDiagonal

open ExteriorAlgebra
open Submission.ExteriorPfaffian

variable {α : Type*} [Fintype α] [LinearOrder α]

noncomputable def coordinateDiagonal (c : α → ℝ) :
    Coordinate α →ₗ[ℝ] Coordinate α where
  toFun v i := c i * v i
  map_add' _ _ := by
    ext
    simp only [Pi.add_apply]
    ring
  map_smul' _ _ := by
    ext
    simp [mul_left_comm]

@[simp]
theorem coordinateDiagonal_coordinateBasis
    (c : α → ℝ) (i : α) :
    coordinateDiagonal c (coordinateBasis i) =
      c i • coordinateBasis i := by
  classical
  ext j
  by_cases hji : j = i
  · subst j
    simp [coordinateDiagonal, coordinateBasis]
  · simp [coordinateDiagonal, coordinateBasis, hji]

@[simp]
theorem exteriorMap_coordinateDiagonal_edgeWedge
    (c : α → ℝ) (i j : α) :
    ExteriorAlgebra.map (coordinateDiagonal c) (edgeWedge i j) =
      (c i * c j) • edgeWedge i j := by
  rw [edgeWedge, map_mul,
    ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι,
    coordinateDiagonal_coordinateBasis,
    coordinateDiagonal_coordinateBasis]
  simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm (c j) (c i)]

theorem exteriorMap_coordinateDiagonal_wedgeBasis
    (c : α → ℝ) (s : Finset α) :
    ExteriorAlgebra.map (coordinateDiagonal c) (wedgeBasis s) =
      (∏ k : Fin s.card,
        c (Set.powersetCard.ofFinEmbEquiv.symm
          (Set.powersetCard.ofCard rfl : Set.powersetCard α s.card) k)) •
        wedgeBasis s := by
  simp only [wedgeBasis,
    ExteriorAlgebra.basis_apply_ofCard coordinateBasis rfl]
  rw [ExteriorAlgebra.map_apply_ιMulti]
  have hfamily :
      coordinateDiagonal c ∘ coordinateBasis ∘
          Set.powersetCard.ofFinEmbEquiv.symm
            (Set.powersetCard.ofCard rfl :
              Set.powersetCard α s.card) =
        fun k =>
          c (Set.powersetCard.ofFinEmbEquiv.symm
              (Set.powersetCard.ofCard rfl :
                Set.powersetCard α s.card) k) •
            coordinateBasis
              (Set.powersetCard.ofFinEmbEquiv.symm
                (Set.powersetCard.ofCard rfl :
                  Set.powersetCard α s.card) k) := by
    funext k
    exact coordinateDiagonal_coordinateBasis _ _
  rw [hfamily]
  simpa only [ExteriorAlgebra.ιMulti_family, Function.comp_def] using
    ((ExteriorAlgebra.ιMulti ℝ s.card).map_smul_univ
      (fun k =>
        c (Set.powersetCard.ofFinEmbEquiv.symm
          (Set.powersetCard.ofCard rfl :
            Set.powersetCard α s.card) k))
      (fun k =>
        coordinateBasis
          (Set.powersetCard.ofFinEmbEquiv.symm
            (Set.powersetCard.ofCard rfl :
              Set.powersetCard α s.card) k)))

noncomputable def topCoefficientLinear :
    ExteriorAlgebra ℝ (Coordinate α) →ₗ[ℝ] ℝ :=
  (coordinateBasis (α := α)).ExteriorAlgebra.coord Finset.univ

@[simp]
theorem topCoefficientLinear_apply
    (x : ExteriorAlgebra ℝ (Coordinate α)) :
    topCoefficientLinear x = topCoefficient x := rfl

theorem topCoefficient_map_coordinateDiagonal
    (c : α → ℝ) (x : ExteriorAlgebra ℝ (Coordinate α)) :
    topCoefficient (ExteriorAlgebra.map (coordinateDiagonal c) x) =
      (∏ i : α, c i) * topCoefficient x := by
  let b := (coordinateBasis (α := α)).ExteriorAlgebra
  let lhs : ExteriorAlgebra ℝ (Coordinate α) →ₗ[ℝ] ℝ :=
    topCoefficientLinear.comp
      (ExteriorAlgebra.map (coordinateDiagonal c)).toLinearMap
  let rhs : ExteriorAlgebra ℝ (Coordinate α) →ₗ[ℝ] ℝ :=
    (∏ i : α, c i) • topCoefficientLinear
  have hmaps : lhs = rhs := by
    apply b.ext
    intro s
    simp only [lhs, rhs, LinearMap.comp_apply, LinearMap.smul_apply,
      topCoefficientLinear_apply]
    change
      topCoefficient
          (ExteriorAlgebra.map (coordinateDiagonal c)
            (wedgeBasis (α := α) s)) =
        (∏ i : α, c i) *
          topCoefficient (wedgeBasis (α := α) s)
    by_cases hs : s = Finset.univ
    · subst s
      rw [exteriorMap_coordinateDiagonal_wedgeBasis]
      simp only [topCoefficient_smul, topCoefficient_wedgeBasis_univ,
        mul_one]
      apply Function.Bijective.prod_comp
      apply (Fintype.bijective_iff_injective_and_card _).2
      constructor
      · exact
          (Set.powersetCard.ofFinEmbEquiv.symm
            (Set.powersetCard.ofCard rfl :
              Set.powersetCard α (Fintype.card α))).injective
      · exact Fintype.card_fin _
    ·
      rw [exteriorMap_coordinateDiagonal_wedgeBasis]
      simp [hs]
  exact LinearMap.congr_fun hmaps x

end Submission.ExteriorDiagonal
