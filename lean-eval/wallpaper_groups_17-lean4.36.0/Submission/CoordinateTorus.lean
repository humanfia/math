import Submission.IntegralDihedral

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

/-- A planar vector specified by its two standard-basis coordinates. -/
def standardPlaneVector (x y : ℝ) : E 2 :=
  x • standardBasis 2 0 + y • standardBasis 2 1

@[simp]
theorem standardBasis_repr_standardPlaneVector_zero (x y : ℝ) :
    (standardBasis 2).repr (standardPlaneVector x y) 0 = x := by
  simp [standardPlaneVector]

@[simp]
theorem standardBasis_repr_standardPlaneVector_one (x y : ℝ) :
    (standardBasis 2).repr (standardPlaneVector x y) 1 = y := by
  simp [standardPlaneVector]

/-- Standard-coordinate specification of a planar vector is injective. -/
theorem standardPlaneVector_eq_iff (x y x' y' : ℝ) :
    standardPlaneVector x y = standardPlaneVector x' y' ↔
      x = x' ∧ y = y' := by
  constructor
  · intro h
    have hr := congrArg (standardBasis 2).repr h
    constructor
    · simpa using
        congrArg (fun f : Fin 2 →₀ ℝ => f 0) hr
    · simpa using
        congrArg (fun f : Fin 2 →₀ ℝ => f 1) hr
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Every planar vector is reconstructed from its two standard coordinates. -/
theorem standardPlaneVector_repr (v : E 2) :
    standardPlaneVector
        ((standardBasis 2).repr v 0)
        ((standardBasis 2).repr v 1) =
      v := by
  apply (standardBasis 2).repr.injective
  ext i
  fin_cases i <;> simp

/-- Coordinate subtraction agrees with subtraction of planar vectors. -/
theorem standardPlaneVector_sub (x y x' y' : ℝ) :
    standardPlaneVector x y - standardPlaneVector x' y' =
      standardPlaneVector (x - x') (y - y') := by
  simp [standardPlaneVector, sub_smul]
  module

/-- A vector is in the standard lattice exactly when both coordinates are integers. -/
theorem mem_standardLattice_iff_coordinates
    (v : E 2) :
    v ∈ standardLattice 2 ↔
      ∃ m n : ℤ,
        v = standardPlaneVector (m : ℝ) (n : ℝ) := by
  let b : Module.Basis (Fin 2) ℝ (E 2) := standardBasis 2
  constructor
  · intro hv
    have hv' :
        v ∈ Submodule.span ℤ (Set.range b) := by
      simpa [b, standardLattice] using hv
    obtain ⟨m, hm⟩ :=
      (b.mem_span_iff_repr_mem ℤ v).mp hv' 0
    obtain ⟨n, hn⟩ :=
      (b.mem_span_iff_repr_mem ℤ v).mp hv' 1
    refine ⟨m, n, ?_⟩
    apply b.repr.injective
    ext i
    fin_cases i
    · simpa [b] using hm.symm
    · simpa [b] using hn.symm
  · rintro ⟨m, n, rfl⟩
    change
      standardPlaneVector (m : ℝ) (n : ℝ) ∈
        Submodule.span ℤ (Set.range (standardBasis 2))
    apply
      ((standardBasis 2).mem_span_iff_repr_mem ℤ
        (standardPlaneVector (m : ℝ) (n : ℝ))).mpr
    intro i
    fin_cases i
    · exact ⟨m, by simp⟩
    · exact ⟨n, by simp⟩

/--
Two coordinate representatives define the same standard-torus point exactly
when both coordinate differences are integers.
-/
theorem standardTorusMk_planeVector_eq_iff
    (x y x' y' : ℝ) :
    standardTorusMk 2 (standardPlaneVector x y) =
        standardTorusMk 2 (standardPlaneVector x' y') ↔
      ∃ m n : ℤ,
        x - x' = m ∧ y - y' = n := by
  change
    (↑(standardPlaneVector x y) : standardTorus 2) =
        ↑(standardPlaneVector x' y') ↔ _
  rw [QuotientAddGroup.eq_iff_sub_mem, standardPlaneVector_sub]
  change
    standardPlaneVector (x - x') (y - y') ∈ standardLattice 2 ↔ _
  rw [mem_standardLattice_iff_coordinates]
  constructor
  · rintro ⟨m, n, h⟩
    have hcoords :=
      (standardPlaneVector_eq_iff
        (x - x') (y - y') (m : ℝ) (n : ℝ)).mp h
    exact ⟨m, n, hcoords.1, hcoords.2⟩
  · rintro ⟨m, n, hm, hn⟩
    exact ⟨m, n, (standardPlaneVector_eq_iff _ _ _ _).mpr
      ⟨by exact_mod_cast hm, by exact_mod_cast hn⟩⟩

/-- Every point of the standard torus has a two-coordinate representative. -/
theorem standardTorus_exists_planeVector_rep
    (t : standardTorus 2) :
    ∃ x y : ℝ,
      t = standardTorusMk 2 (standardPlaneVector x y) := by
  obtain ⟨v, hv⟩ :=
    QuotientAddGroup.mk'_surjective
      (standardLattice 2).toAddSubgroup t
  refine
    ⟨(standardBasis 2).repr v 0,
      (standardBasis 2).repr v 1, ?_⟩
  rw [← hv]
  exact congrArg (standardTorusMk 2) (standardPlaneVector_repr v).symm

/-- A coordinate presentation of a standard-torus point. -/
def standardTorusPoint (x y : ℝ) : standardTorus 2 :=
  standardTorusMk 2 (standardPlaneVector x y)

@[simp]
theorem standardTorusPoint_add (x y x' y' : ℝ) :
    standardTorusPoint x y + standardTorusPoint x' y' =
      standardTorusPoint (x + x') (y + y') := by
  change
    standardTorusMk 2
        (standardPlaneVector x y + standardPlaneVector x' y') =
      standardTorusMk 2 (standardPlaneVector (x + x') (y + y'))
  congr 1
  simp [standardPlaneVector, add_smul]
  module

@[simp]
theorem standardTorusPoint_zero :
    standardTorusPoint 0 0 = 0 := by
  simp [standardTorusPoint, standardPlaneVector]

@[simp]
theorem standardTorusPoint_neg (x y : ℝ) :
    -standardTorusPoint x y = standardTorusPoint (-x) (-y) := by
  change
    standardTorusMk 2 (-standardPlaneVector x y) =
      standardTorusMk 2 (standardPlaneVector (-x) (-y))
  congr 1
  simp [standardPlaneVector]
  module

/-- The four coordinate half-points of the standard torus. -/
def standardTorusHalfPoint (i j : Fin 2) : standardTorus 2 :=
  standardTorusPoint (((i : ℕ) : ℝ) / 2) (((j : ℕ) : ℝ) / 2)

/-- Every two-torsion point of the standard two-torus is a coordinate half-point. -/
theorem standardTorus_eq_halfPoint_of_add_self_eq_zero
    (t : standardTorus 2) (htorsion : t + t = 0) :
    ∃ i j : Fin 2, t = standardTorusHalfPoint i j := by
  obtain ⟨x, y, ht⟩ := standardTorus_exists_planeVector_rep t
  have hdouble :
      standardTorusPoint (2 * x) (2 * y) =
        standardTorusPoint 0 0 := by
    calc
      standardTorusPoint (2 * x) (2 * y) =
          standardTorusPoint x y + standardTorusPoint x y := by
            rw [standardTorusPoint_add]
            congr 2 <;> ring
      _ = t + t := by
        simpa [standardTorusPoint] using
          congrArg (fun u : standardTorus 2 => u + u) ht.symm
      _ = 0 := htorsion
      _ = standardTorusPoint 0 0 := standardTorusPoint_zero.symm
  obtain ⟨m, n, hm, hn⟩ :=
    (standardTorusMk_planeVector_eq_iff
      (2 * x) (2 * y) 0 0).mp hdouble
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' m
  · obtain ⟨l, hl | hl⟩ := Int.even_or_odd' n
    · refine ⟨0, 0, ?_⟩
      rw [ht]
      have hmk : (m : ℝ) = 2 * (k : ℝ) := by
        exact_mod_cast hk
      have hnl : (n : ℝ) = 2 * (l : ℝ) := by
        exact_mod_cast hl
      have hxy :
          standardTorusPoint x y = standardTorusPoint 0 0 := by
        apply
          (standardTorusMk_planeVector_eq_iff x y 0 0).mpr
        refine ⟨k, l, ?_, ?_⟩ <;>
          norm_num at hm hn ⊢ <;>
          linarith
      simpa [standardTorusPoint, standardTorusHalfPoint] using hxy
    · refine ⟨0, 1, ?_⟩
      rw [ht]
      have hmk : (m : ℝ) = 2 * (k : ℝ) := by
        exact_mod_cast hk
      have hnl : (n : ℝ) = 2 * (l : ℝ) + 1 := by
        exact_mod_cast hl
      have hxy :
          standardTorusPoint x y =
            standardTorusPoint 0 (1 / 2) := by
        apply
          (standardTorusMk_planeVector_eq_iff x y 0 (1 / 2)).mpr
        refine ⟨k, l, ?_, ?_⟩ <;>
          norm_num at hm hn ⊢ <;>
          linarith
      simpa [standardTorusPoint, standardTorusHalfPoint] using hxy
  · obtain ⟨l, hl | hl⟩ := Int.even_or_odd' n
    · refine ⟨1, 0, ?_⟩
      rw [ht]
      have hmk : (m : ℝ) = 2 * (k : ℝ) + 1 := by
        exact_mod_cast hk
      have hnl : (n : ℝ) = 2 * (l : ℝ) := by
        exact_mod_cast hl
      have hxy :
          standardTorusPoint x y =
            standardTorusPoint (1 / 2) 0 := by
        apply
          (standardTorusMk_planeVector_eq_iff x y (1 / 2) 0).mpr
        refine ⟨k, l, ?_, ?_⟩ <;>
          norm_num at hm hn ⊢ <;>
          linarith
      simpa [standardTorusPoint, standardTorusHalfPoint] using hxy
    · refine ⟨1, 1, ?_⟩
      rw [ht]
      have hmk : (m : ℝ) = 2 * (k : ℝ) + 1 := by
        exact_mod_cast hk
      have hnl : (n : ℝ) = 2 * (l : ℝ) + 1 := by
        exact_mod_cast hl
      have hxy :
          standardTorusPoint x y =
            standardTorusPoint (1 / 2) (1 / 2) := by
        apply
          (standardTorusMk_planeVector_eq_iff x y
            (1 / 2) (1 / 2)).mpr
        refine ⟨k, l, ?_, ?_⟩ <;>
          norm_num at hm hn ⊢ <;>
          linarith
      simpa [standardTorusPoint, standardTorusHalfPoint] using hxy

/-- The real linear map whose standard-basis matrix is an integer matrix. -/
def integralMatrixLinearMap
    (M : Matrix (Fin 2) (Fin 2) ℤ) : E 2 →ₗ[ℝ] E 2 :=
  Matrix.toLin (standardBasis 2) (standardBasis 2)
    (M.map (Int.castRingHom ℝ))

/-- Coordinate formula for the real action of an integer matrix. -/
theorem integralMatrixLinearMap_standardPlaneVector
    (M : Matrix (Fin 2) (Fin 2) ℤ) (x y : ℝ) :
    integralMatrixLinearMap M (standardPlaneVector x y) =
      standardPlaneVector
        ((M 0 0 : ℝ) * x + (M 0 1 : ℝ) * y)
        ((M 1 0 : ℝ) * x + (M 1 1 : ℝ) * y) := by
  apply (standardBasis 2).repr.injective
  ext i
  fin_cases i <;>
    simp [integralMatrixLinearMap, standardPlaneVector,
      Fin.sum_univ_two] <;>
    ring

/-- Every integer matrix sends the standard lattice into itself. -/
theorem integralMatrixLinearMap_mem_standardLattice
    (M : Matrix (Fin 2) (Fin 2) ℤ) (v : E 2)
    (hv : v ∈ standardLattice 2) :
    integralMatrixLinearMap M v ∈ standardLattice 2 := by
  obtain ⟨m, n, rfl⟩ :=
    (mem_standardLattice_iff_coordinates v).mp hv
  rw [integralMatrixLinearMap_standardPlaneVector]
  apply (mem_standardLattice_iff_coordinates _).mpr
  refine
    ⟨M 0 0 * m + M 0 1 * n,
      M 1 0 * m + M 1 1 * n, ?_⟩
  congr 1 <;> norm_num

/-- The additive action induced by an integer matrix on the standard torus. -/
def integralMatrixTorusMap
    (M : Matrix (Fin 2) (Fin 2) ℤ) :
    standardTorus 2 →+ standardTorus 2 :=
  QuotientAddGroup.map
    (standardLattice 2).toAddSubgroup
    (standardLattice 2).toAddSubgroup
    (integralMatrixLinearMap M).toAddMonoidHom
    (integralMatrixLinearMap_mem_standardLattice M)

@[simp]
theorem integralMatrixTorusMap_planeVector
    (M : Matrix (Fin 2) (Fin 2) ℤ) (x y : ℝ) :
    integralMatrixTorusMap M
        (standardTorusMk 2 (standardPlaneVector x y)) =
      standardTorusMk 2
        (standardPlaneVector
          ((M 0 0 : ℝ) * x + (M 0 1 : ℝ) * y)
          ((M 1 0 : ℝ) * x + (M 1 1 : ℝ) * y)) := by
  change
    standardTorusMk 2
        (integralMatrixLinearMap M (standardPlaneVector x y)) = _
  rw [integralMatrixLinearMap_standardPlaneVector]

/--
The order-six rotation has a unique fixed point on the standard torus.
-/
theorem integralRotationSix_torus_fixed_eq_zero
    (t : standardTorus 2)
    (hfix :
      integralMatrixTorusMap integralRotationSixMatrix t = t) :
    t = 0 := by
  obtain ⟨x, y, ht⟩ := standardTorus_exists_planeVector_rep t
  have hcoords :
      standardTorusPoint (-y) (x + y) =
        standardTorusPoint x y := by
    simpa [ht, integralRotationSixMatrix, standardTorusPoint] using hfix
  obtain ⟨m, n, hm, hn⟩ :=
    (standardTorusMk_planeVector_eq_iff
      (-y) (x + y) x y).mp hcoords
  rw [ht]
  have hxy :
      standardTorusPoint x y = standardTorusPoint 0 0 := by
    apply (standardTorusMk_planeVector_eq_iff x y 0 0).mpr
    refine ⟨n, -(m + n), ?_, ?_⟩ <;>
      norm_num at hm hn ⊢ <;>
      linarith
  exact hxy.trans standardTorusPoint_zero

/-- The order-four rotation has the two diagonal half-points as fixed points. -/
theorem integralRotationFour_torus_fixed_eq_halfPoint
    (t : standardTorus 2)
    (hfix :
      integralMatrixTorusMap integralRotationFourMatrix t = t) :
    ∃ i : Fin 2, t = standardTorusHalfPoint i i := by
  obtain ⟨x, y, ht⟩ := standardTorus_exists_planeVector_rep t
  have hcoords :
      standardTorusPoint (-y) x = standardTorusPoint x y := by
    simpa [ht, integralRotationFourMatrix, standardTorusPoint] using hfix
  obtain ⟨m, n, hm, hn⟩ :=
    (standardTorusMk_planeVector_eq_iff (-y) x x y).mp hcoords
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' (n - m)
  · refine ⟨0, ?_⟩
    rw [ht]
    have hmnk : ((n - m : ℤ) : ℝ) = 2 * (k : ℝ) := by
      exact_mod_cast hk
    have hxy :
        standardTorusPoint x y = standardTorusPoint 0 0 := by
      apply (standardTorusMk_planeVector_eq_iff x y 0 0).mpr
      refine ⟨k, k - n, ?_, ?_⟩ <;>
        norm_num at hm hn hmnk ⊢ <;>
        linarith
    simpa [standardTorusPoint, standardTorusHalfPoint] using hxy
  · refine ⟨1, ?_⟩
    rw [ht]
    have hmnk : ((n - m : ℤ) : ℝ) = 2 * (k : ℝ) + 1 := by
      exact_mod_cast hk
    have hxy :
        standardTorusPoint x y =
          standardTorusPoint (1 / 2) (1 / 2) := by
      apply
        (standardTorusMk_planeVector_eq_iff
          x y (1 / 2) (1 / 2)).mpr
      refine ⟨k, k - n, ?_, ?_⟩ <;>
        norm_num at hm hn hmnk ⊢ <;>
        linarith
    simpa [standardTorusPoint, standardTorusHalfPoint] using hxy

/-- The three diagonal third-points of the standard torus. -/
def standardTorusThirdPoint (i : Fin 3) : standardTorus 2 :=
  standardTorusPoint (((i : ℕ) : ℝ) / 3) (((i : ℕ) : ℝ) / 3)

/--
The order-three rotation has precisely the three diagonal third-point
possibilities as fixed points.
-/
theorem integralRotationThree_torus_fixed_eq_thirdPoint
    (t : standardTorus 2)
    (hfix :
      integralMatrixTorusMap integralRotationThreeMatrix t = t) :
    ∃ i : Fin 3, t = standardTorusThirdPoint i := by
  obtain ⟨x, y, ht⟩ := standardTorus_exists_planeVector_rep t
  have hcoords :
      standardTorusPoint (-x - y) x =
        standardTorusPoint x y := by
    simpa [sub_eq_add_neg, ht, integralRotationThreeMatrix,
      standardTorusPoint] using hfix
  obtain ⟨m, n, hm, hn⟩ :=
    (standardTorusMk_planeVector_eq_iff
      (-x - y) x x y).mp hcoords
  let z : ℤ := n - m
  let r : ℤ := z % 3
  let k : ℤ := z / 3
  have hzDecomp : z = 3 * k + r := by
    have hdiv := Int.emod_add_mul_ediv z 3
    dsimp [k, r]
    omega
  have hrLower : 0 ≤ r :=
    Int.emod_nonneg z (by norm_num)
  have hrUpper : r < 3 :=
    Int.emod_lt_of_pos z (by norm_num)
  have hx : 3 * x = (z : ℝ) := by
    dsimp [z]
    norm_num at hm hn ⊢
    linarith
  have hy : y = x - n := by
    linarith
  have hzDecompReal :
      (z : ℝ) = 3 * (k : ℝ) + (r : ℝ) := by
    exact_mod_cast hzDecomp
  interval_cases r
  · refine ⟨0, ?_⟩
    rw [ht]
    have hxy :
        standardTorusPoint x y = standardTorusPoint 0 0 := by
      apply (standardTorusMk_planeVector_eq_iff x y 0 0).mpr
      refine ⟨k, k - n, ?_, ?_⟩ <;>
        norm_num at hx hy hzDecompReal ⊢ <;>
        linarith
    simpa [standardTorusPoint, standardTorusThirdPoint] using hxy
  · refine ⟨1, ?_⟩
    rw [ht]
    have hxy :
        standardTorusPoint x y =
          standardTorusPoint (1 / 3) (1 / 3) := by
      apply
        (standardTorusMk_planeVector_eq_iff
          x y (1 / 3) (1 / 3)).mpr
      refine ⟨k, k - n, ?_, ?_⟩ <;>
        norm_num at hx hy hzDecompReal ⊢ <;>
        linarith
    simpa [standardTorusPoint, standardTorusThirdPoint] using hxy
  · refine ⟨2, ?_⟩
    rw [ht]
    have hxy :
        standardTorusPoint x y =
          standardTorusPoint (2 / 3) (2 / 3) := by
      apply
        (standardTorusMk_planeVector_eq_iff
          x y (2 / 3) (2 / 3)).mpr
      refine ⟨k, k - n, ?_, ?_⟩ <;>
        norm_num at hx hy hzDecompReal ⊢ <;>
        linarith
    simpa [standardTorusPoint, standardTorusThirdPoint] using hxy

end

end Submission.Catalogue
