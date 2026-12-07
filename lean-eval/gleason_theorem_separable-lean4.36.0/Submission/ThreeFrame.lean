import Submission.Regularity

open scoped InnerProductSpace
open Set Submodule Module

namespace Submission.Helpers

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

variable {ι : Type v}

/-- The isometric coordinate embedding determined by three distinct members
of a Hilbert basis. -/
noncomputable def threeCoordinateLinearMap
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ : ι) :
    EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] H where
  toFun x := x 0 • b i₀ + x 1 • b i₁ + x 2 • b i₂
  map_add' x y := by
    simp only [PiLp.add_apply, add_smul]
    module
  map_smul' c x := by
    simp only [PiLp.smul_apply, RingHom.id_apply]
    module

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
@[simp]
theorem threeCoordinateLinearMap_apply
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ : ι)
    (x : EuclideanSpace ℂ (Fin 3)) :
    threeCoordinateLinearMap b i₀ i₁ i₂ x =
      x 0 • b i₀ + x 1 • b i₁ + x 2 • b i₂ := rfl

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem inner_threeCoordinateLinearMap
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ : ι)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (x y : EuclideanSpace ℂ (Fin 3)) :
    inner ℂ (threeCoordinateLinearMap b i₀ i₁ i₂ x)
        (threeCoordinateLinearMap b i₀ i₁ i₂ y) =
      inner ℂ x y := by
  classical
  have hb : ∀ i j, inner ℂ (b i) (b j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  change inner ℂ
      (x 0 • b i₀ + x 1 • b i₁ + x 2 • b i₂)
      (y 0 • b i₀ + y 1 • b i₁ + y 2 • b i₂) =
    inner ℂ x y
  rw [PiLp.inner_apply]
  simp only [inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, RCLike.inner_apply',
    Fin.sum_univ_succ, Fin.isValue]
  rw [hb i₀ i₀, hb i₀ i₁, hb i₀ i₂, hb i₁ i₀, hb i₁ i₁,
    hb i₁ i₂, hb i₂ i₀, hb i₂ i₁, hb i₂ i₂]
  simp [h01, h02, h12, Ne.symm h01, Ne.symm h02, Ne.symm h12]
  ring

/-- The preceding coordinate embedding bundled as a linear isometry. -/
noncomputable def threeCoordinateLinearIsometry
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ : ι)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    EuclideanSpace ℂ (Fin 3) →ₗᵢ[ℂ] H :=
  (threeCoordinateLinearMap b i₀ i₁ i₂).isometryOfInner
    (inner_threeCoordinateLinearMap b i₀ i₁ i₂ h01 h02 h12)

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
@[simp]
theorem threeCoordinateLinearIsometry_apply
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ : ι)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (x : EuclideanSpace ℂ (Fin 3)) :
    threeCoordinateLinearIsometry b i₀ i₁ i₂ h01 h02 h12 x =
      x 0 • b i₀ + x 1 • b i₁ + x 2 • b i₂ := rfl

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
@[simp]
theorem threeCoordinateLinearIsometry_basisFun
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ : ι)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (m : Fin 3) :
    threeCoordinateLinearIsometry b i₀ i₁ i₂ h01 h02 h12
        (EuclideanSpace.basisFun (Fin 3) ℂ m) =
      ![b i₀, b i₁, b i₂] m := by
  classical
  fin_cases m <;>
    simp [threeCoordinateLinearIsometry_apply]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem inner_threeCoordinateLinearIsometry_basis_eq_zero
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ j : ι)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hj0 : j ≠ i₀) (hj1 : j ≠ i₁) (hj2 : j ≠ i₂)
    (x : EuclideanSpace ℂ (Fin 3)) :
    inner ℂ (threeCoordinateLinearIsometry b i₀ i₁ i₂ h01 h02 h12 x)
      (b j) = 0 := by
  classical
  have hb : ∀ i k, inner ℂ (b i) (b k) = if i = k then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  simp [threeCoordinateLinearIsometry_apply, hb, Ne.symm hj0,
    Ne.symm hj1, Ne.symm hj2]

/-- Replace three selected basis vectors by an arbitrary unitary change of
coordinates on their span. -/
noncomputable def threeCoordinateFamily
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ : ι)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (d : Fin 3 → EuclideanSpace ℂ (Fin 3)) : ι → H := by
  classical
  let L := threeCoordinateLinearIsometry b i₀ i₁ i₂ h01 h02 h12
  exact Function.update
    (Function.update (Function.update b i₀ (L (d 0))) i₁ (L (d 1)))
    i₂ (L (d 2))

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
@[simp]
theorem threeCoordinateFamily_apply_zero
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ : ι)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (d : Fin 3 → EuclideanSpace ℂ (Fin 3)) :
    threeCoordinateFamily b i₀ i₁ i₂ h01 h02 h12 d i₀ =
      threeCoordinateLinearIsometry b i₀ i₁ i₂ h01 h02 h12 (d 0) := by
  simp [threeCoordinateFamily, h01, h02]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
@[simp]
theorem threeCoordinateFamily_apply_one
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ : ι)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (d : Fin 3 → EuclideanSpace ℂ (Fin 3)) :
    threeCoordinateFamily b i₀ i₁ i₂ h01 h02 h12 d i₁ =
      threeCoordinateLinearIsometry b i₀ i₁ i₂ h01 h02 h12 (d 1) := by
  simp [threeCoordinateFamily, h12]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
@[simp]
theorem threeCoordinateFamily_apply_two
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ : ι)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (d : Fin 3 → EuclideanSpace ℂ (Fin 3)) :
    threeCoordinateFamily b i₀ i₁ i₂ h01 h02 h12 d i₂ =
      threeCoordinateLinearIsometry b i₀ i₁ i₂ h01 h02 h12 (d 2) := by
  simp [threeCoordinateFamily]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem threeCoordinateFamily_apply_of_ne
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ j : ι)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (d : Fin 3 → EuclideanSpace ℂ (Fin 3))
    (hj0 : j ≠ i₀) (hj1 : j ≠ i₁) (hj2 : j ≠ i₂) :
    threeCoordinateFamily b i₀ i₁ i₂ h01 h02 h12 d j = b j := by
  simp [threeCoordinateFamily, hj0, hj1, hj2]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem threeCoordinateFamily_orthonormal
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ : ι)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (d : Fin 3 → EuclideanSpace ℂ (Fin 3)) (hd : Orthonormal ℂ d) :
    Orthonormal ℂ (threeCoordinateFamily b i₀ i₁ i₂ h01 h02 h12 d) := by
  let L := threeCoordinateLinearIsometry b i₀ i₁ i₂ h01 h02 h12
  have hLd : Orthonormal ℂ (L ∘ d) := hd.comp_linearIsometry L
  constructor
  · intro i
    by_cases hi0 : i = i₀
    · subst i
      simpa [L, Function.comp_def] using hLd.norm_eq_one 0
    by_cases hi1 : i = i₁
    · subst i
      simpa [L, Function.comp_def] using hLd.norm_eq_one 1
    by_cases hi2 : i = i₂
    · subst i
      simpa [L, Function.comp_def] using hLd.norm_eq_one 2
    rw [threeCoordinateFamily_apply_of_ne b i₀ i₁ i₂ i
      h01 h02 h12 d hi0 hi1 hi2]
    exact b.orthonormal.norm_eq_one i
  · intro i j hij
    by_cases hi0 : i = i₀
    · subst i
      by_cases hj0 : j = i₀
      · subst j
        exact (hij rfl).elim
      by_cases hj1 : j = i₁
      · subst j
        simpa [L, Function.comp_def] using hLd.2 (show (0 : Fin 3) ≠ 1 by decide)
      by_cases hj2 : j = i₂
      · subst j
        simpa [L, Function.comp_def] using hLd.2 (show (0 : Fin 3) ≠ 2 by decide)
      rw [threeCoordinateFamily_apply_zero,
        threeCoordinateFamily_apply_of_ne b i₀ i₁ i₂ j
          h01 h02 h12 d hj0 hj1 hj2]
      exact inner_threeCoordinateLinearIsometry_basis_eq_zero
        b i₀ i₁ i₂ j h01 h02 h12 hj0 hj1 hj2 (d 0)
    by_cases hi1 : i = i₁
    · subst i
      by_cases hj0 : j = i₀
      · subst j
        simpa [L, Function.comp_def] using hLd.2 (show (1 : Fin 3) ≠ 0 by decide)
      by_cases hj1 : j = i₁
      · subst j
        exact (hij rfl).elim
      by_cases hj2 : j = i₂
      · subst j
        simpa [L, Function.comp_def] using hLd.2 (show (1 : Fin 3) ≠ 2 by decide)
      rw [threeCoordinateFamily_apply_one,
        threeCoordinateFamily_apply_of_ne b i₀ i₁ i₂ j
          h01 h02 h12 d hj0 hj1 hj2]
      exact inner_threeCoordinateLinearIsometry_basis_eq_zero
        b i₀ i₁ i₂ j h01 h02 h12 hj0 hj1 hj2 (d 1)
    by_cases hi2 : i = i₂
    · subst i
      by_cases hj0 : j = i₀
      · subst j
        simpa [L, Function.comp_def] using hLd.2 (show (2 : Fin 3) ≠ 0 by decide)
      by_cases hj1 : j = i₁
      · subst j
        simpa [L, Function.comp_def] using hLd.2 (show (2 : Fin 3) ≠ 1 by decide)
      by_cases hj2 : j = i₂
      · subst j
        exact (hij rfl).elim
      rw [threeCoordinateFamily_apply_two,
        threeCoordinateFamily_apply_of_ne b i₀ i₁ i₂ j
          h01 h02 h12 d hj0 hj1 hj2]
      exact inner_threeCoordinateLinearIsometry_basis_eq_zero
        b i₀ i₁ i₂ j h01 h02 h12 hj0 hj1 hj2 (d 2)
    by_cases hj0 : j = i₀
    · subst j
      rw [threeCoordinateFamily_apply_of_ne b i₀ i₁ i₂ i
          h01 h02 h12 d hi0 hi1 hi2,
        threeCoordinateFamily_apply_zero]
      exact inner_eq_zero_symm.mp
        (inner_threeCoordinateLinearIsometry_basis_eq_zero
          b i₀ i₁ i₂ i h01 h02 h12 hi0 hi1 hi2 (d 0))
    by_cases hj1 : j = i₁
    · subst j
      rw [threeCoordinateFamily_apply_of_ne b i₀ i₁ i₂ i
          h01 h02 h12 d hi0 hi1 hi2,
        threeCoordinateFamily_apply_one]
      exact inner_eq_zero_symm.mp
        (inner_threeCoordinateLinearIsometry_basis_eq_zero
          b i₀ i₁ i₂ i h01 h02 h12 hi0 hi1 hi2 (d 1))
    by_cases hj2 : j = i₂
    · subst j
      rw [threeCoordinateFamily_apply_of_ne b i₀ i₁ i₂ i
          h01 h02 h12 d hi0 hi1 hi2,
        threeCoordinateFamily_apply_two]
      exact inner_eq_zero_symm.mp
        (inner_threeCoordinateLinearIsometry_basis_eq_zero
          b i₀ i₁ i₂ i h01 h02 h12 hi0 hi1 hi2 (d 2))
    rw [threeCoordinateFamily_apply_of_ne b i₀ i₁ i₂ i
        h01 h02 h12 d hi0 hi1 hi2,
      threeCoordinateFamily_apply_of_ne b i₀ i₁ i₂ j
        h01 h02 h12 d hj0 hj1 hj2]
    exact b.orthonormal.2 hij

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem span_threeCoordinateFamily_ge
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ : ι)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (d : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3))) :
    span ℂ (range b) ≤
      span ℂ (range (threeCoordinateFamily b i₀ i₁ i₂ h01 h02 h12 d)) := by
  classical
  let L := threeCoordinateLinearIsometry b i₀ i₁ i₂ h01 h02 h12
  let S := span ℂ
    (range (threeCoordinateFamily b i₀ i₁ i₂ h01 h02 h12 d))
  have hLd (r : Fin 3) : L (d r) ∈ S := by
    fin_cases r
    · exact subset_span ⟨i₀, by simp [L]⟩
    · exact subset_span ⟨i₁, by simp [L]⟩
    · exact subset_span ⟨i₂, by simp [L]⟩
  have hcoordinate (m : Fin 3) :
      L (EuclideanSpace.basisFun (Fin 3) ℂ m) ∈ S := by
    rw [← d.sum_repr (EuclideanSpace.basisFun (Fin 3) ℂ m)]
    simp only [map_sum, map_smul]
    exact sum_mem fun r _ ↦ S.smul_mem _ (hLd r)
  refine span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  by_cases hi0 : i = i₀
  · subst i
    simpa [L] using hcoordinate 0
  by_cases hi1 : i = i₁
  · subst i
    simpa [L] using hcoordinate 1
  by_cases hi2 : i = i₂
  · subst i
    simpa [L] using hcoordinate 2
  exact subset_span ⟨i,
    (threeCoordinateFamily_apply_of_ne b i₀ i₁ i₂ i h01 h02 h12 d
      hi0 hi1 hi2)⟩

/-- A unitary change on three coordinates of a Hilbert basis. -/
noncomputable def threeCoordinateHilbertBasis
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ : ι)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (d : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3))) :
    HilbertBasis ι ℂ H :=
  HilbertBasis.mk
    (threeCoordinateFamily_orthonormal b i₀ i₁ i₂ h01 h02 h12 d
      d.orthonormal)
    (by
      rw [← b.dense_span]
      exact topologicalClosure_mono
        (span_threeCoordinateFamily_ge b i₀ i₁ i₂ h01 h02 h12 d))

omit [TopologicalSpace.SeparableSpace H] in
@[simp]
theorem threeCoordinateHilbertBasis_apply
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ : ι)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (d : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)))
    (i : ι) :
    threeCoordinateHilbertBasis b i₀ i₁ i₂ h01 h02 h12 d i =
      threeCoordinateFamily b i₀ i₁ i₂ h01 h02 h12 d i := by
  simp [threeCoordinateHilbertBasis]

open LeanEval.Analysis

omit [TopologicalSpace.SeparableSpace H] in
/-- The frame sum over three selected coordinates is invariant under an
arbitrary unitary change on their span. -/
theorem frameQuadratic_threeCoordinate_sum
    (f : SphereFrameFunction.{u, v} H)
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ : ι)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (d : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3))) :
    ∑ r : Fin 3,
        frameQuadratic f
          (threeCoordinateLinearIsometry b i₀ i₁ i₂ h01 h02 h12 (d r)) =
      frameQuadratic f (b i₀) + frameQuadratic f (b i₁) +
        frameQuadratic f (b i₂) := by
  classical
  let b' := threeCoordinateHilbertBasis b i₀ i₁ i₂ h01 h02 h12 d
  let g : ι → ℝ := fun i ↦ f.f (basisPoint b i)
  let x₀ : ℝ := f.f (basisPoint b' i₀)
  let x₁ : ℝ := f.f (basisPoint b' i₁)
  let x₂ : ℝ := f.f (basisPoint b' i₂)
  have hfun :
      (fun i ↦ f.f (basisPoint b' i)) =
        Function.update
          (Function.update (Function.update g i₀ x₀) i₁ x₁) i₂ x₂ := by
    funext i
    by_cases hi2 : i = i₂
    · subst i
      rw [Function.update_self]
    by_cases hi1 : i = i₁
    · subst i
      rw [Function.update_of_ne h12, Function.update_self]
    by_cases hi0 : i = i₀
    · subst i
      rw [Function.update_of_ne h02, Function.update_of_ne h01,
        Function.update_self]
    rw [Function.update_of_ne hi2, Function.update_of_ne hi1,
      Function.update_of_ne hi0]
    change f.f (basisPoint b' i) = f.f (basisPoint b i)
    congr 1
    apply Subtype.ext
    change b' i = b i
    simp [b', threeCoordinateFamily_apply_of_ne, hi0, hi1, hi2]
  have hs : HasSum g 1 := f.basis_sum b
  have hs' :
      HasSum
        (Function.update
          (Function.update (Function.update g i₀ x₀) i₁ x₁) i₂ x₂) 1 := by
    rw [← hfun]
    exact f.basis_sum b'
  have hs₀ := hs.update i₀ x₀
  have hs₁ := hs₀.update i₁ x₁
  have hs₂ := hs₁.update i₂ x₂
  have heq := hs₂.unique hs'
  simp only [Function.update_of_ne (Ne.symm h01),
    Function.update_of_ne (Ne.symm h02),
    Function.update_of_ne (Ne.symm h12)] at heq
  have hb'0 :
      (basisPoint b' i₀ : H) =
        threeCoordinateLinearIsometry b i₀ i₁ i₂ h01 h02 h12 (d 0) := by
    change threeCoordinateHilbertBasis b i₀ i₁ i₂ h01 h02 h12 d i₀ =
      threeCoordinateLinearIsometry b i₀ i₁ i₂ h01 h02 h12 (d 0)
    rw [threeCoordinateHilbertBasis_apply, threeCoordinateFamily_apply_zero]
  have hb'1 :
      (basisPoint b' i₁ : H) =
        threeCoordinateLinearIsometry b i₀ i₁ i₂ h01 h02 h12 (d 1) := by
    change threeCoordinateHilbertBasis b i₀ i₁ i₂ h01 h02 h12 d i₁ =
      threeCoordinateLinearIsometry b i₀ i₁ i₂ h01 h02 h12 (d 1)
    rw [threeCoordinateHilbertBasis_apply, threeCoordinateFamily_apply_one]
  have hb'2 :
      (basisPoint b' i₂ : H) =
        threeCoordinateLinearIsometry b i₀ i₁ i₂ h01 h02 h12 (d 2) := by
    change threeCoordinateHilbertBasis b i₀ i₁ i₂ h01 h02 h12 d i₂ =
      threeCoordinateLinearIsometry b i₀ i₁ i₂ h01 h02 h12 (d 2)
    rw [threeCoordinateHilbertBasis_apply, threeCoordinateFamily_apply_two]
  have hq0 :
      frameQuadratic f
          (threeCoordinateLinearIsometry b i₀ i₁ i₂ h01 h02 h12 (d 0)) =
        x₀ := by
    rw [← hb'0]
    exact frameQuadratic_sphere f (basisPoint b' i₀)
  have hq1 :
      frameQuadratic f
          (threeCoordinateLinearIsometry b i₀ i₁ i₂ h01 h02 h12 (d 1)) =
        x₁ := by
    rw [← hb'1]
    exact frameQuadratic_sphere f (basisPoint b' i₁)
  have hq2 :
      frameQuadratic f
          (threeCoordinateLinearIsometry b i₀ i₁ i₂ h01 h02 h12 (d 2)) =
        x₂ := by
    rw [← hb'2]
    exact frameQuadratic_sphere f (basisPoint b' i₂)
  have hbase0 : frameQuadratic f (b i₀) = g i₀ := by
    exact frameQuadratic_sphere f (basisPoint b i₀)
  have hbase1 : frameQuadratic f (b i₁) = g i₁ := by
    exact frameQuadratic_sphere f (basisPoint b i₁)
  have hbase2 : frameQuadratic f (b i₂) = g i₂ := by
    exact frameQuadratic_sphere f (basisPoint b i₂)
  rw [Fin.sum_univ_three, hq0, hq1, hq2, hbase0, hbase1, hbase2]
  linarith

omit [TopologicalSpace.SeparableSpace H] in
/-- The same three-coordinate sum theorem for an orthonormal family. -/
theorem frameQuadratic_threeCoordinate_sum_of_orthonormal
    (f : SphereFrameFunction.{u, v} H)
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ : ι)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (d : Fin 3 → EuclideanSpace ℂ (Fin 3)) (hd : Orthonormal ℂ d) :
    ∑ r : Fin 3,
        frameQuadratic f
          (threeCoordinateLinearIsometry b i₀ i₁ i₂ h01 h02 h12 (d r)) =
      frameQuadratic f (b i₀) + frameQuadratic f (b i₁) +
        frameQuadratic f (b i₂) := by
  classical
  have hcard :
      Fintype.card (Fin 3) =
        Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) := by simp
  let d₀ : Basis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
    basisOfOrthonormalOfCardEqFinrank hd hcard
  have hd₀ : (d₀ : Fin 3 → EuclideanSpace ℂ (Fin 3)) = d :=
    coe_basisOfOrthonormalOfCardEqFinrank hd hcard
  let d' : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
    d₀.toOrthonormalBasis (by simpa [hd₀] using hd)
  have hd' : (d' : Fin 3 → EuclideanSpace ℂ (Fin 3)) = d := by
    dsimp only [d']
    rw [Module.Basis.coe_toOrthonormalBasis]
    exact hd₀
  simpa only [hd'] using
    frameQuadratic_threeCoordinate_sum f b i₀ i₁ i₂ h01 h02 h12 d'

/-- Three nonnegative lengths satisfying the triangle inequalities can be
realized as three complex numbers with zero sum. -/
theorem exists_complex_triangle
    {A B C : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hAB : A ≤ B + C) (hBA : B ≤ A + C) (hCA : C ≤ A + B) :
    ∃ z₂ z₃ : ℂ,
      (A : ℂ) + z₂ + z₃ = 0 ∧
      ‖z₂‖ ^ 2 = B ^ 2 ∧ ‖z₃‖ ^ 2 = C ^ 2 := by
  let X : ℝ := (C ^ 2 - A ^ 2 - B ^ 2) / (2 * A)
  have hfac :
      0 ≤ (A + B - C) * (A + B + C) *
        (A + C - B) * (B + C - A) := by
    have h₁ : 0 ≤ A + B - C := by linarith
    have h₂ : 0 ≤ A + B + C := by linarith
    have h₃ : 0 ≤ A + C - B := by linarith
    have h₄ : 0 ≤ B + C - A := by linarith
    positivity
  have hrad : 0 ≤ B ^ 2 - X ^ 2 := by
    have hid :
        4 * A ^ 2 * (B ^ 2 - X ^ 2) =
          (A + B - C) * (A + B + C) *
            (A + C - B) * (B + C - A) := by
      dsimp [X]
      field_simp [ne_of_gt hA]
      ring
    nlinarith [sq_pos_of_pos hA]
  let Y : ℝ := Real.sqrt (B ^ 2 - X ^ 2)
  let z₂ : ℂ := ⟨X, Y⟩
  let z₃ : ℂ := -(A : ℂ) - z₂
  have hY : Y ^ 2 = B ^ 2 - X ^ 2 := Real.sq_sqrt hrad
  have hX : 2 * A * X = C ^ 2 - A ^ 2 - B ^ 2 := by
    dsimp [X]
    field_simp [ne_of_gt hA]
  refine ⟨z₂, z₃, ?_, ?_, ?_⟩
  · simp [z₃]
  · rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z₂]
    nlinarith
  · rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z₃, z₂, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
      Complex.sub_im, Complex.neg_im, Complex.ofReal_im]
    nlinarith

theorem balanced_heron_nonneg
    {u v : ℝ} (hu₀ : 1 / 2 ≤ u) (hu₁ : u ≤ 1)
    (hv₀ : 1 / 2 ≤ v) (hv₁ : v ≤ 1)
    (huv : u + v ≤ 3 / 2) :
    0 ≤ 4 * u * ((1 - v) * v) - (v - u - u * v) ^ 2 := by
  let E : ℝ → ℝ :=
    fun x ↦ 4 * x * ((1 - v) * v) - (v - x - x * v) ^ 2
  by_cases hv : v = 1
  · subst v
    have hu : u = 1 / 2 := by linarith
    subst u
    norm_num [E]
  have hvlt : v < 1 := lt_of_le_of_ne hv₁ hv
  have huhi : u ≤ 3 / 2 - v := by linarith
  have hElo : 0 ≤ E (1 / 2) := by
    have hfactor :
        E (1 / 2) = (1 - v) * (9 * v - 1) / 4 := by
      dsimp [E]
      ring
    rw [hfactor]
    have h₁ : 0 ≤ 1 - v := by linarith
    have h₂ : 0 ≤ 9 * v - 1 := by linarith
    positivity
  have hEhi : 0 ≤ E (3 / 2 - v) := by
    have hfactor :
        E (3 / 2 - v) =
          (1 - v) * (v - 1 / 2) *
            (v ^ 2 - 3 / 2 * v + 9 / 2) := by
      dsimp [E]
      ring
    have hquad : 0 ≤ v ^ 2 - 3 / 2 * v + 9 / 2 := by
      nlinarith [sq_nonneg (v - 3 / 4)]
    rw [hfactor]
    have h₁ : 0 ≤ 1 - v := by linarith
    have h₂ : 0 ≤ v - 1 / 2 := by linarith
    positivity
  have hchord :
      (1 - v) * E u =
        (3 / 2 - v - u) * E (1 / 2) +
          (u - 1 / 2) * E (3 / 2 - v) +
          (u - 1 / 2) * (3 / 2 - v - u) *
            (1 - v) * (1 + v) ^ 2 := by
    dsimp [E]
    ring
  have hnonneg :
      0 ≤
        (3 / 2 - v - u) * E (1 / 2) +
          (u - 1 / 2) * E (3 / 2 - v) +
          (u - 1 / 2) * (3 / 2 - v - u) *
            (1 - v) * (1 + v) ^ 2 := by
    have h₁ : 0 ≤ 3 / 2 - v - u := by linarith
    have h₂ : 0 ≤ u - 1 / 2 := by linarith
    have h₃ : 0 ≤ 1 - v := by linarith
    positivity
  change 0 ≤ E u
  nlinarith

theorem balanced_product_triangle
    {a b c : ℝ}
    (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (_hc₀ : 0 ≤ c)
    (ha₁ : a ≤ 1 / 2) (hb₁ : b ≤ 1 / 2) (hc₁ : c ≤ 1 / 2)
    (hsum : a + b + c = 1) :
    let A := Real.sqrt (1 - a)
    let B := Real.sqrt (b * (1 - b))
    let C := Real.sqrt ((1 - c) * (1 - b))
    A ≤ B + C ∧ B ≤ A + C ∧ C ≤ A + B := by
  let u : ℝ := 1 - a
  let v : ℝ := 1 - b
  let A : ℝ := Real.sqrt u
  let B : ℝ := Real.sqrt ((1 - v) * v)
  let C : ℝ := Real.sqrt ((2 - u - v) * v)
  have hu₀ : 1 / 2 ≤ u := by dsimp [u]; linarith
  have hu₁ : u ≤ 1 := by dsimp [u]; linarith
  have hv₀ : 1 / 2 ≤ v := by dsimp [v]; linarith
  have hv₁ : v ≤ 1 := by dsimp [v]; linarith
  have huv : u + v ≤ 3 / 2 := by
    dsimp [u, v]
    linarith
  have htwo : 0 ≤ 2 - u - v := by
    dsimp [u, v]
    linarith
  have hA₀ : 0 ≤ A := Real.sqrt_nonneg _
  have hB₀ : 0 ≤ B := Real.sqrt_nonneg _
  have hC₀ : 0 ≤ C := Real.sqrt_nonneg _
  have hApos : 0 < A := Real.sqrt_pos.2 (by linarith)
  have hA2 : A ^ 2 = u := Real.sq_sqrt (by linarith)
  have hB2 : B ^ 2 = (1 - v) * v :=
    Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have hC2 : C ^ 2 = (2 - u - v) * v :=
    Real.sq_sqrt (mul_nonneg htwo (by linarith))
  have hD :
      0 ≤ 4 * A ^ 2 * B ^ 2 -
        (C ^ 2 - A ^ 2 - B ^ 2) ^ 2 := by
    rw [hA2, hB2, hC2]
    convert balanced_heron_nonneg hu₀ hu₁ hv₀ hv₁ huv using 1
    all_goals ring
  have hprod :
      0 ≤ (A + B - C) * (A + B + C) *
        (A + C - B) * (B + C - A) := by
    calc
      0 ≤ 4 * A ^ 2 * B ^ 2 -
          (C ^ 2 - A ^ 2 - B ^ 2) ^ 2 := hD
      _ = (A + B - C) * (A + B + C) *
          (A + C - B) * (B + C - A) := by ring
  have hAB : A ≤ B + C := by
    by_contra h
    have hneg : B + C - A < 0 := by linarith
    have hp₁ : 0 < A + B - C := by linarith
    have hp₂ : 0 < A + B + C := by linarith
    have hp₃ : 0 < A + C - B := by linarith
    have :
        (A + B - C) * (A + B + C) *
            (A + C - B) * (B + C - A) < 0 := by
      exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hp₁ hp₂) hp₃) hneg
    linarith
  have hBA : B ≤ A + C := by
    by_contra h
    have hneg : A + C - B < 0 := by linarith
    have hp₁ : 0 < A + B - C := by linarith
    have hp₂ : 0 < A + B + C := by linarith
    have hp₃ : 0 < B + C - A := by linarith
    have :
        (A + B - C) * (A + B + C) *
            (A + C - B) * (B + C - A) < 0 := by
      exact mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (mul_pos hp₁ hp₂) hneg) hp₃
    linarith
  have hCA : C ≤ A + B := by
    by_contra h
    have hneg : A + B - C < 0 := by linarith
    have hp₁ : 0 < A + B + C := by linarith
    have hp₂ : 0 < A + C - B := by linarith
    have hp₃ : 0 < B + C - A := by linarith
    have :
        (A + B - C) * (A + B + C) *
            (A + C - B) * (B + C - A) < 0 := by
      exact mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hp₁) hp₂) hp₃
    linarith
  dsimp [A, B, C, u, v] at hAB hBA hCA
  rw [show 2 - (1 - a) - (1 - b) = 1 - c by linarith] at hAB hBA hCA
  rw [show 1 - (1 - b) = b by ring] at hAB hBA hCA
  exact ⟨hAB, hBA, hCA⟩

/-- A balanced doubly stochastic coefficient pattern is unistochastic in
complex dimension three. -/
theorem exists_balanced_coefficient_basis
    {a b c : ℝ}
    (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (hc₀ : 0 ≤ c)
    (ha₁ : a ≤ 1 / 2) (hb₁ : b ≤ 1 / 2) (hc₁ : c ≤ 1 / 2)
    (hsum : a + b + c = 1) :
    ∃ d : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)),
      d 0 =
        WithLp.toLp 2 ![((Real.sqrt ((1 - a) / 2) : ℝ) : ℂ),
          ((Real.sqrt ((1 - b) / 2) : ℝ) : ℂ),
          ((Real.sqrt ((1 - c) / 2) : ℝ) : ℂ)] ∧
      ‖(d 1) 0‖ ^ 2 = 1 / 2 ∧
      ‖(d 1) 1‖ ^ 2 = b / 2 ∧
      ‖(d 1) 2‖ ^ 2 = (1 - b) / 2 ∧
      ‖(d 2) 0‖ ^ 2 = a / 2 ∧
      ‖(d 2) 1‖ ^ 2 = 1 / 2 ∧
      ‖(d 2) 2‖ ^ 2 = (1 - a) / 2 := by
  classical
  let A : ℝ := Real.sqrt (1 - a)
  let B : ℝ := Real.sqrt (b * (1 - b))
  let C : ℝ := Real.sqrt ((1 - c) * (1 - b))
  have hApos : 0 < A := Real.sqrt_pos.2 (by linarith)
  have hB₀ : 0 ≤ B := Real.sqrt_nonneg _
  have hC₀ : 0 ≤ C := Real.sqrt_nonneg _
  obtain ⟨hAB, hBA, hCA⟩ :=
    balanced_product_triangle ha₀ hb₀ hc₀ ha₁ hb₁ hc₁ hsum
  obtain ⟨z₂, z₃, hzsum, hz₂, hz₃⟩ :=
    exists_complex_triangle hApos hB₀ hC₀ hAB hBA hCA
  let r : Fin 3 → ℝ :=
    ![(1 - a) / 2, (1 - b) / 2, (1 - c) / 2]
  let p : Fin 3 → ℝ :=
    ![1 / 2, b / 2, (1 - b) / 2]
  let z : Fin 3 → ℂ := ![(A : ℂ), z₂, z₃]
  let V : EuclideanSpace ℂ (Fin 3) :=
    WithLp.toLp 2 (fun i ↦ ((Real.sqrt (r i) : ℝ) : ℂ))
  let U : EuclideanSpace ℂ (Fin 3) :=
    WithLp.toLp 2 (fun i ↦ z i / ((2 * Real.sqrt (r i) : ℝ) : ℂ))
  have hrpos (i : Fin 3) : 0 < r i := by
    fin_cases i <;> simp [r] <;> linarith
  have hA2 : A ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  have hB2 : B ^ 2 = b * (1 - b) :=
    Real.sq_sqrt (mul_nonneg hb₀ (by linarith))
  have hC2 : C ^ 2 = (1 - c) * (1 - b) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have hzcoord (i : Fin 3) : ‖z i‖ ^ 2 = 4 * r i * p i := by
    fin_cases i
    · change ‖(A : ℂ)‖ ^ 2 = 4 * ((1 - a) / 2) * (1 / 2)
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (le_of_lt hApos), hA2]
      ring
    · change ‖z₂‖ ^ 2 = 4 * ((1 - b) / 2) * (b / 2)
      rw [hz₂, hB2]
      ring
    · change ‖z₃‖ ^ 2 = 4 * ((1 - c) / 2) * ((1 - b) / 2)
      rw [hz₃, hC2]
      ring
  have hVcoord (i : Fin 3) : ‖V i‖ ^ 2 = r i := by
    simp only [V, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sq_sqrt (le_of_lt (hrpos i))
  have hUcoord (i : Fin 3) : ‖U i‖ ^ 2 = p i := by
    simp only [U, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow]
    rw [hzcoord]
    have hden : |2 * Real.sqrt (r i)| ^ 2 = 4 * r i := by
      rw [abs_of_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 (hrpos i)))]
      nlinarith [Real.sq_sqrt (le_of_lt (hrpos i))]
    rw [hden]
    field_simp [ne_of_gt (hrpos i)]
  have hVnormsq : ‖V‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [hVcoord]
    simp [r, Fin.sum_univ_succ]
    linarith
  have hUnormsq : ‖U‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [hUcoord]
    simp [p, Fin.sum_univ_three]
    ring
  have hVnorm : ‖V‖ = 1 := by
    nlinarith [norm_nonneg V]
  have hUnorm : ‖U‖ = 1 := by
    nlinarith [norm_nonneg U]
  have hterm (i : Fin 3) : inner ℂ (V i) (U i) = z i / 2 := by
    have hsqrt : Real.sqrt (r i) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 (hrpos i))
    have hsqrtC : (((Real.sqrt (r i) : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsqrt
    rw [RCLike.inner_apply]
    change (z i / (((2 * Real.sqrt (r i) : ℝ) : ℂ))) *
        star (((Real.sqrt (r i) : ℝ) : ℂ)) = z i / 2
    rw [← starRingEnd_apply, Complex.conj_ofReal]
    field_simp [hsqrtC]
    norm_num
    ring
  have hVU : inner ℂ V U = 0 := by
    rw [PiLp.inner_apply]
    simp_rw [hterm]
    simp [z, Fin.sum_univ_succ]
    linear_combination hzsum / 2
  obtain ⟨W, hWnorm, hVW, hUW⟩ :=
    exists_unit_orthogonal_pair_of_rank
      (H := EuclideanSpace ℂ (Fin 3)) (by
        rw [← Module.finrank_eq_rank ℂ]
        simp) V U
  let w : Fin 3 → EuclideanSpace ℂ (Fin 3) := ![V, U, W]
  have hw : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro i j
    have hUV : inner ℂ U V = 0 := inner_eq_zero_symm.mp hVU
    have hWV : inner ℂ W V = 0 := inner_eq_zero_symm.mp hVW
    have hWU : inner ℂ W U = 0 := inner_eq_zero_symm.mp hUW
    fin_cases i <;> fin_cases j <;>
      simp [w, inner_self_eq_norm_sq_to_K, hVnorm, hUnorm, hWnorm,
        hVU, hUV, hVW, hWV, hUW, hWU]
  have hcard :
      Fintype.card (Fin 3) =
        Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) := by simp
  let d₀ : Basis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
    basisOfOrthonormalOfCardEqFinrank hw hcard
  have hd₀ : (d₀ : Fin 3 → EuclideanSpace ℂ (Fin 3)) = w :=
    coe_basisOfOrthonormalOfCardEqFinrank hw hcard
  let d : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
    d₀.toOrthonormalBasis (by simpa [hd₀] using hw)
  have hd : (d : Fin 3 → EuclideanSpace ℂ (Fin 3)) = w := by
    dsimp only [d]
    rw [Module.Basis.coe_toOrthonormalBasis]
    exact hd₀
  have hWcoord (i : Fin 3) : ‖W i‖ ^ 2 = 1 - r i - p i := by
    have hrow := d.sum_sq_norm_inner_left
      (EuclideanSpace.basisFun (Fin 3) ℂ i)
    simp only [EuclideanSpace.basisFun_inner,
      OrthonormalBasis.norm_eq_one, one_pow] at hrow
    simp_rw [hd] at hrow
    rw [Fin.sum_univ_three] at hrow
    change ‖V i‖ ^ 2 + ‖U i‖ ^ 2 + ‖W i‖ ^ 2 = 1 at hrow
    rw [hVcoord, hUcoord] at hrow
    linarith
  have hdV : d 0 = V := by
    rw [hd]
    rfl
  have hdU : d 1 = U := by
    rw [hd]
    rfl
  have hdW : d 2 = W := by
    rw [hd]
    rfl
  refine ⟨d, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdV]
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  · rw [hdU]
    have h := hUcoord 0
    change ‖U 0‖ ^ 2 = 1 / 2 at h
    exact h
  · rw [hdU]
    have h := hUcoord 1
    change ‖U 1‖ ^ 2 = b / 2 at h
    exact h
  · rw [hdU]
    have h := hUcoord 2
    change ‖U 2‖ ^ 2 = (1 - b) / 2 at h
    exact h
  · rw [hdW]
    have h := hWcoord 0
    change ‖W 0‖ ^ 2 = 1 - (1 - a) / 2 - 1 / 2 at h
    linarith
  · rw [hdW]
    have h := hWcoord 1
    change ‖W 1‖ ^ 2 = 1 - (1 - b) / 2 - b / 2 at h
    linarith
  · rw [hdW]
    have h := hWcoord 2
    change ‖W 2‖ ^ 2 = 1 - (1 - c) / 2 - (1 - b) / 2 at h
    linarith

end Submission.Helpers
