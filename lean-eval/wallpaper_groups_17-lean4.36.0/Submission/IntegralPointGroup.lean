import Submission.NormalizedResidue
import Submission.PlanarPointGroup
import Mathlib.NumberTheory.Modular

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open scoped MatrixGroups

/--
Conjugation by the intrinsic-lattice normalization identifies the isometric
point group with the normalized point group.
-/
noncomputable def isometricToNormalizedPointGroupHom
    (G : CrystallographicGroup 2) :
    (isometricLinearPartHom G).range →*
      (normalizedLinearPartHom G).range where
  toFun A :=
    ⟨normalizingLinear G * A.1.toLinearEquiv *
        (normalizingLinear G)⁻¹,
      by
        rcases A.property with ⟨g, hg⟩
        let h : normalizedAffineImage G :=
          ⟨normalizingAffine G * g.1.toAffineEquiv *
              (normalizingAffine G)⁻¹,
            (mem_normalizedAffineImage_iff G _).mpr ⟨g, rfl⟩⟩
        refine ⟨h, ?_⟩
        have hglinear :
            g.1.linearIsometryEquiv.toLinearEquiv =
              A.1.toLinearEquiv := by
          exact congrArg LinearIsometryEquiv.toLinearEquiv hg
        change
          normalizingLinear G *
              g.1.linearIsometryEquiv.toLinearEquiv *
                (normalizingLinear G)⁻¹ =
            normalizingLinear G * A.1.toLinearEquiv *
              (normalizingLinear G)⁻¹
        rw [hglinear]⟩
  map_one' := by
    apply Subtype.ext
    change normalizingLinear G * 1 * (normalizingLinear G)⁻¹ = 1
    group
  map_mul' A B := by
    apply Subtype.ext
    change
      normalizingLinear G *
            (A.1.toLinearEquiv * B.1.toLinearEquiv) *
              (normalizingLinear G)⁻¹ =
        (normalizingLinear G * A.1.toLinearEquiv *
            (normalizingLinear G)⁻¹) *
          (normalizingLinear G * B.1.toLinearEquiv *
            (normalizingLinear G)⁻¹)
    group

/-- The normalized and isometric point groups are multiplicatively equivalent. -/
noncomputable def isometricPointGroupEquivNormalized
    (G : CrystallographicGroup 2) :
    (isometricLinearPartHom G).range ≃*
      (normalizedLinearPartHom G).range := by
  apply MulEquiv.ofBijective (isometricToNormalizedPointGroupHom G)
  constructor
  · intro A B hAB
    apply Subtype.ext
    apply LinearIsometryEquiv.toLinearEquiv_injective
    have hval := congrArg Subtype.val hAB
    change
      normalizingLinear G * A.1.toLinearEquiv *
          (normalizingLinear G)⁻¹ =
        normalizingLinear G * B.1.toLinearEquiv *
          (normalizingLinear G)⁻¹ at hval
    calc
      A.1.toLinearEquiv =
          (normalizingLinear G)⁻¹ *
            (normalizingLinear G * A.1.toLinearEquiv *
              (normalizingLinear G)⁻¹) *
                normalizingLinear G := by group
      _ =
          (normalizingLinear G)⁻¹ *
            (normalizingLinear G * B.1.toLinearEquiv *
              (normalizingLinear G)⁻¹) *
                normalizingLinear G :=
        congrArg
          (fun L =>
            (normalizingLinear G)⁻¹ * L * normalizingLinear G)
          hval
      _ = B.1.toLinearEquiv := by group
  · intro B
    rcases B.property with ⟨h, hh⟩
    rcases (mem_normalizedAffineImage_iff G h.1).mp h.property with
      ⟨g, hg⟩
    let A : (isometricLinearPartHom G).range :=
      ⟨g.1.linearIsometryEquiv, ⟨g, rfl⟩⟩
    refine ⟨A, ?_⟩
    apply Subtype.ext
    have hhlinear : h.1.linear = B.1 := by
      simpa only [normalizedLinearPartHom_apply] using hh
    change
      normalizingLinear G *
            g.1.linearIsometryEquiv.toLinearEquiv *
              (normalizingLinear G)⁻¹ =
        B.1
    rw [← hhlinear, hg]
    rfl

/-- Point-group normalization preserves determinant. -/
theorem isometricToNormalizedPointGroup_det
    (G : CrystallographicGroup 2)
    (A : (isometricLinearPartHom G).range) :
    LinearMap.det
        (((isometricPointGroupEquivNormalized G A).1 :
          E 2 ≃ₗ[ℝ] E 2) : E 2 →ₗ[ℝ] E 2) =
      LinearMap.det
        (A.1.toLinearEquiv : E 2 →ₗ[ℝ] E 2) := by
  change
    LinearMap.det
        ((normalizingLinear G * A.1.toLinearEquiv *
          (normalizingLinear G)⁻¹ : E 2 ≃ₗ[ℝ] E 2) :
            E 2 →ₗ[ℝ] E 2) =
      LinearMap.det
        (A.1.toLinearEquiv : E 2 →ₗ[ℝ] E 2)
  have hdet :
      LinearEquiv.det
          (normalizingLinear G * A.1.toLinearEquiv *
            (normalizingLinear G)⁻¹) =
        LinearEquiv.det A.1.toLinearEquiv := by
    simp only [map_mul, map_inv]
    rw [mul_comm (LinearEquiv.det (normalizingLinear G))
      (LinearEquiv.det A.1.toLinearEquiv)]
    simp [mul_assoc]
  simpa only [LinearEquiv.coe_det] using
    congrArg Units.val hdet

/-- Point-group normalization preserves trace. -/
theorem isometricToNormalizedPointGroup_trace
    (G : CrystallographicGroup 2)
    (A : (isometricLinearPartHom G).range) :
    LinearMap.trace ℝ (E 2)
        (((isometricPointGroupEquivNormalized G A).1 :
          E 2 ≃ₗ[ℝ] E 2) : E 2 →ₗ[ℝ] E 2) =
      LinearMap.trace ℝ (E 2)
        (A.1.toLinearEquiv : E 2 →ₗ[ℝ] E 2) := by
  change
    LinearMap.trace ℝ (E 2)
        ((normalizingLinear G * A.1.toLinearEquiv *
          (normalizingLinear G)⁻¹ : E 2 ≃ₗ[ℝ] E 2) :
            E 2 →ₗ[ℝ] E 2) =
      LinearMap.trace ℝ (E 2)
        (A.1.toLinearEquiv : E 2 →ₗ[ℝ] E 2)
  exact LinearMap.trace_conj'
    (A.1.toLinearEquiv : E 2 →ₗ[ℝ] E 2)
    (normalizingLinear G)

/-- Every normalized point-group trace lies in the planar isometry interval. -/
theorem normalizedPointGroup_trace_mem_Icc
    (G : CrystallographicGroup 2)
    (A : (normalizedLinearPartHom G).range) :
    LinearMap.trace ℝ (E 2)
        (A.1 : E 2 →ₗ[ℝ] E 2) ∈
      Set.Icc (-2 : ℝ) 2 := by
  let B : (isometricLinearPartHom G).range :=
    (isometricPointGroupEquivNormalized G).symm A
  have hBA : isometricPointGroupEquivNormalized G B = A :=
    (isometricPointGroupEquivNormalized G).apply_symm_apply A
  have htrace := isometricToNormalizedPointGroup_trace G B
  rw [hBA] at htrace
  rw [htrace]
  exact linearIsometry_trace_mem_Icc B.1

/-- The standard coordinate vectors, regarded as a `ℤ`-basis of the standard lattice. -/
def standardLatticeZBasis (d : ℕ) :
    Module.Basis (Fin d) ℤ (standardLattice d) :=
  (standardBasis d).restrictScalars ℤ

@[simp]
theorem standardLatticeZBasis_apply (d : ℕ) (i : Fin d) :
    ((standardLatticeZBasis d i : standardLattice d) : E d) =
      standardBasis d i := by
  exact
    (standardBasis d).restrictScalars_apply ℤ i

/--
A normalized point-group element restricted to the standard integer lattice.
This retains the integral structure that is forgotten by its ambient real
linear equivalence.
-/
def normalizedLatticeAutomorphism
    (G : CrystallographicGroup 2)
    (A : (normalizedLinearPartHom G).range) :
    standardLattice 2 ≃ₗ[ℤ] standardLattice 2 where
  toFun v :=
    ⟨A.1 v,
      (normalizedPointGroup_preserves_standardLattice G A v).mp
        v.property⟩
  invFun v :=
    ⟨A.1.symm v,
      (normalizedPointGroup_preserves_standardLattice
        G A (A.1.symm v)).mpr (by
          rw [A.1.apply_symm_apply]
          exact v.property)⟩
  map_add' x y := by
    apply Subtype.ext
    exact A.1.map_add (x : E 2) (y : E 2)
  map_smul' n x := by
    apply Subtype.ext
    exact map_zsmul A.1 n (x : E 2)
  left_inv x := by
    apply Subtype.ext
    exact A.1.symm_apply_apply x
  right_inv x := by
    apply Subtype.ext
    exact A.1.apply_symm_apply x

@[simp]
theorem coe_normalizedLatticeAutomorphism
    (G : CrystallographicGroup 2)
    (A : (normalizedLinearPartHom G).range)
    (v : standardLattice 2) :
    ((normalizedLatticeAutomorphism G A v :
        standardLattice 2) : E 2) =
      A.1 (v : E 2) :=
  rfl

/-- Restriction to the standard lattice is multiplicative. -/
def normalizedLatticeAutomorphismHom
    (G : CrystallographicGroup 2) :
    (normalizedLinearPartHom G).range →*
      (standardLattice 2 ≃ₗ[ℤ] standardLattice 2) where
  toFun := normalizedLatticeAutomorphism G
  map_one' := by
    apply LinearEquiv.ext
    intro v
    apply Subtype.ext
    rfl
  map_mul' A B := by
    apply LinearEquiv.ext
    intro v
    apply Subtype.ext
    rfl

/-- Integral matrices and automorphisms of the standard lattice are equivalent. -/
def standardLatticeAutomorphismMatrixEquiv :
    (standardLattice 2 ≃ₗ[ℤ] standardLattice 2) ≃*
      Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  ((Matrix.GeneralLinearGroup.toLin' (standardLatticeZBasis 2)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ
      (standardLattice 2))).symm

/-- The normalized point group represented faithfully in `GL(2, ℤ)`. -/
def normalizedIntegralPointGroupHom
    (G : CrystallographicGroup 2) :
    (normalizedLinearPartHom G).range →*
      Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  standardLatticeAutomorphismMatrixEquiv.toMonoidHom.comp
    (normalizedLatticeAutomorphismHom G)

/--
Interpreting the integral matrix on the standard-lattice basis recovers the
restricted normalized linear transformation.
-/
theorem normalizedIntegralPointGroupHom_toLinearEquiv
    (G : CrystallographicGroup 2)
    (A : (normalizedLinearPartHom G).range) :
    (Matrix.GeneralLinearGroup.toLin' (standardLatticeZBasis 2)
        (normalizedIntegralPointGroupHom G A)).toLinearEquiv =
      normalizedLatticeAutomorphism G A := by
  have h :=
    standardLatticeAutomorphismMatrixEquiv.symm_apply_apply
      (normalizedLatticeAutomorphism G A)
  exact h

/-- Matrix entries agree with the real matrix after casting `ℤ` to `ℝ`. -/
theorem normalizedIntegralPointGroupHom_entry_cast
    (G : CrystallographicGroup 2)
    (A : (normalizedLinearPartHom G).range)
    (i j : Fin 2) :
    (((↑(normalizedIntegralPointGroupHom G A) :
          Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ℝ) =
      LinearMap.toMatrix (standardBasis 2) (standardBasis 2)
        (A.1 : E 2 →ₗ[ℝ] E 2) i j := by
  have haction :=
    DFunLike.congr_fun
      (normalizedIntegralPointGroupHom_toLinearEquiv G A)
      (standardLatticeZBasis 2 j)
  have hcoordinate :=
    congrArg
      (fun v : standardLattice 2 =>
        (standardLatticeZBasis 2).repr v i)
      haction
  rw [Matrix.GeneralLinearGroup.toLin'_apply] at hcoordinate
  rw [Fintype.linearCombination_apply,
    ← (standardLatticeZBasis 2).equivFun_symm_apply,
    ← (standardLatticeZBasis 2).equivFun_apply,
    (standardLatticeZBasis 2).equivFun.apply_symm_apply] at hcoordinate
  have hreprSelf :
      (((standardLatticeZBasis 2).repr
        (standardLatticeZBasis 2 j) : Fin 2 →₀ ℤ) :
          Fin 2 → ℤ) =
        Pi.single j 1 := by
    funext k
    by_cases h : k = j
    · subst k
      simp
    · simp [h]
  rw [hreprSelf, Matrix.mulVec_single_one] at hcoordinate
  have hentry :
      (↑(normalizedIntegralPointGroupHom G A) :
          Matrix (Fin 2) (Fin 2) ℤ) i j =
        (standardLatticeZBasis 2).repr
          (normalizedLatticeAutomorphism G A
            (standardLatticeZBasis 2 j)) i := by
    exact hcoordinate
  rw [hentry, LinearMap.toMatrix_apply]
  have hrepr :=
    (standardBasis 2).restrictScalars_repr_apply ℤ
      (normalizedLatticeAutomorphism G A
        (standardLatticeZBasis 2 j)) i
  change
    (((standardLatticeZBasis 2).repr
      (normalizedLatticeAutomorphism G A
        (standardLatticeZBasis 2 j)) i : ℤ) : ℝ) =
      (standardBasis 2).repr
        (A.1
          (((standardLatticeZBasis 2 j :
            standardLattice 2) : E 2))) i at hrepr
  rw [standardLatticeZBasis_apply] at hrepr
  exact hrepr

/-- The cast of the integral matrix is the matrix of the normalized real map. -/
theorem normalizedIntegralPointGroupHom_matrix_cast
    (G : CrystallographicGroup 2)
    (A : (normalizedLinearPartHom G).range) :
    (↑(normalizedIntegralPointGroupHom G A) :
        Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
      LinearMap.toMatrix (standardBasis 2) (standardBasis 2)
        (A.1 : E 2 →ₗ[ℝ] E 2) := by
  ext i j
  exact normalizedIntegralPointGroupHom_entry_cast G A i j

/-- Traces agree after passing from the integral matrix to real scalars. -/
theorem normalizedIntegralPointGroupHom_trace_cast
    (G : CrystallographicGroup 2)
    (A : (normalizedLinearPartHom G).range) :
    (((↑(normalizedIntegralPointGroupHom G A) :
        Matrix (Fin 2) (Fin 2) ℤ).trace : ℤ) : ℝ) =
      LinearMap.trace ℝ (E 2)
        (A.1 : E 2 →ₗ[ℝ] E 2) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (standardBasis 2)]
  simp only [Matrix.trace_fin_two, Int.cast_add]
  rw [normalizedIntegralPointGroupHom_entry_cast G A 0 0,
    normalizedIntegralPointGroupHom_entry_cast G A 1 1]

/-- The integral trace of a normalized planar point-group element has five possibilities. -/
theorem normalizedIntegralPointGroupHom_trace_cases
    (G : CrystallographicGroup 2)
    (A : (normalizedLinearPartHom G).range) :
    (↑(normalizedIntegralPointGroupHom G A) :
        Matrix (Fin 2) (Fin 2) ℤ).trace = -2 ∨
      (↑(normalizedIntegralPointGroupHom G A) :
        Matrix (Fin 2) (Fin 2) ℤ).trace = -1 ∨
      (↑(normalizedIntegralPointGroupHom G A) :
        Matrix (Fin 2) (Fin 2) ℤ).trace = 0 ∨
      (↑(normalizedIntegralPointGroupHom G A) :
        Matrix (Fin 2) (Fin 2) ℤ).trace = 1 ∨
      (↑(normalizedIntegralPointGroupHom G A) :
        Matrix (Fin 2) (Fin 2) ℤ).trace = 2 := by
  let t : ℤ :=
    (↑(normalizedIntegralPointGroupHom G A) :
      Matrix (Fin 2) (Fin 2) ℤ).trace
  have htcast :
      (t : ℝ) =
        LinearMap.trace ℝ (E 2)
          (A.1 : E 2 →ₗ[ℝ] E 2) :=
    normalizedIntegralPointGroupHom_trace_cast G A
  have hbounds := normalizedPointGroup_trace_mem_Icc G A
  rw [← htcast] at hbounds
  have hlower : (-2 : ℤ) ≤ t := by
    exact_mod_cast hbounds.1
  have hupper : t ≤ (2 : ℤ) := by
    exact_mod_cast hbounds.2
  dsimp [t] at hlower hupper ⊢
  omega

/-- An extremal integral trace forces square one. -/
theorem normalizedPointGroup_sq_eq_one_of_integral_trace_extreme
    (G : CrystallographicGroup 2)
    (A : (normalizedLinearPartHom G).range)
    (htrace :
      (↑(normalizedIntegralPointGroupHom G A) :
          Matrix (Fin 2) (Fin 2) ℤ).trace = -2 ∨
        (↑(normalizedIntegralPointGroupHom G A) :
          Matrix (Fin 2) (Fin 2) ℤ).trace = 2) :
    A ^ 2 = 1 := by
  let B : (isometricLinearPartHom G).range :=
    (isometricPointGroupEquivNormalized G).symm A
  have hBA : isometricPointGroupEquivNormalized G B = A :=
    (isometricPointGroupEquivNormalized G).apply_symm_apply A
  have htraceTransfer := isometricToNormalizedPointGroup_trace G B
  rw [hBA] at htraceTransfer
  have hBpow : B ^ 2 = 1 := by
    apply Subtype.ext
    apply LinearIsometryEquiv.toLinearEquiv_injective
    rcases htrace with hneg | hpos
    · have htraceA :
          LinearMap.trace ℝ (E 2)
              (A.1 : E 2 →ₗ[ℝ] E 2) = -2 := by
        calc
          _ =
              (((↑(normalizedIntegralPointGroupHom G A) :
                Matrix (Fin 2) (Fin 2) ℤ).trace : ℤ) : ℝ) :=
            (normalizedIntegralPointGroupHom_trace_cast G A).symm
          _ = -2 := by rw [hneg]; norm_num
      have htraceB :
          LinearMap.trace ℝ (E 2)
              (B.1.toLinearEquiv : E 2 →ₗ[ℝ] E 2) = -2 :=
        htraceTransfer.symm.trans htraceA
      have hlinear :=
        linearIsometry_eq_neg_of_trace_eq_neg_two B.1 htraceB
      change B.1.toLinearEquiv ^ 2 = 1
      rw [hlinear]
      ext x
      simp [pow_two]
    · have htraceA :
          LinearMap.trace ℝ (E 2)
              (A.1 : E 2 →ₗ[ℝ] E 2) = 2 := by
        calc
          _ =
              (((↑(normalizedIntegralPointGroupHom G A) :
                Matrix (Fin 2) (Fin 2) ℤ).trace : ℤ) : ℝ) :=
            (normalizedIntegralPointGroupHom_trace_cast G A).symm
          _ = 2 := by rw [hpos]; norm_num
      have htraceB :
          LinearMap.trace ℝ (E 2)
              (B.1.toLinearEquiv : E 2 →ₗ[ℝ] E 2) = 2 :=
        htraceTransfer.symm.trans htraceA
      have hlinear :=
        linearIsometry_eq_one_of_trace_eq_two B.1 htraceB
      change B.1.toLinearEquiv ^ 2 = 1
      rw [hlinear]
      simp
  calc
    A ^ 2 = (isometricPointGroupEquivNormalized G B) ^ 2 := by
      rw [hBA]
    _ = isometricPointGroupEquivNormalized G (B ^ 2) := by
      symm
      exact map_pow (isometricPointGroupEquivNormalized G) B 2
    _ = 1 := by rw [hBpow]; exact map_one _

/-- Determinants agree after passing from the integral matrix to real scalars. -/
theorem normalizedIntegralPointGroupHom_det_cast
    (G : CrystallographicGroup 2)
    (A : (normalizedLinearPartHom G).range) :
    (((Matrix.GeneralLinearGroup.det
          (normalizedIntegralPointGroupHom G A) : ℤˣ) : ℤ) : ℝ) =
      LinearMap.det (A.1 : E 2 →ₗ[ℝ] E 2) := by
  let M := normalizedIntegralPointGroupHom G A
  calc
    (((Matrix.GeneralLinearGroup.det M : ℤˣ) : ℤ) : ℝ) =
        Matrix.det
          ((↑M : Matrix (Fin 2) (Fin 2) ℤ).map
            (Int.castRingHom ℝ)) := by
      exact
        ((Int.castRingHom ℝ).map_det
          (↑M : Matrix (Fin 2) (Fin 2) ℤ))
    _ = Matrix.det
        (LinearMap.toMatrix (standardBasis 2) (standardBasis 2)
          (A.1 : E 2 →ₗ[ℝ] E 2)) := by
      rw [normalizedIntegralPointGroupHom_matrix_cast G A]
    _ = LinearMap.det (A.1 : E 2 →ₗ[ℝ] E 2) :=
      LinearMap.det_toMatrix (standardBasis 2)
        (A.1 : E 2 →ₗ[ℝ] E 2)

/-- Integral determinant on the normalized point group. -/
def normalizedIntegralPointGroupDet
    (G : CrystallographicGroup 2) :
    (normalizedLinearPartHom G).range →* ℤˣ :=
  Matrix.GeneralLinearGroup.det.comp
    (normalizedIntegralPointGroupHom G)

/-- Integral determinant one is equivalent to real determinant one. -/
theorem normalizedIntegralPointGroupDet_eq_one_iff
    (G : CrystallographicGroup 2)
    (A : (normalizedLinearPartHom G).range) :
    normalizedIntegralPointGroupDet G A = 1 ↔
      LinearMap.det (A.1 : E 2 →ₗ[ℝ] E 2) = 1 := by
  constructor
  · intro h
    have hval :
        ((Matrix.GeneralLinearGroup.det
          (normalizedIntegralPointGroupHom G A) : ℤˣ) : ℤ) = 1 := by
      simpa [normalizedIntegralPointGroupDet] using
        congrArg Units.val h
    calc
      LinearMap.det (A.1 : E 2 →ₗ[ℝ] E 2) =
          (((Matrix.GeneralLinearGroup.det
            (normalizedIntegralPointGroupHom G A) : ℤˣ) : ℤ) : ℝ) :=
        (normalizedIntegralPointGroupHom_det_cast G A).symm
      _ = 1 := by rw [hval]; norm_num
  · intro h
    apply Units.ext
    have hcast :
        (((Matrix.GeneralLinearGroup.det
          (normalizedIntegralPointGroupHom G A) : ℤˣ) : ℤ) : ℝ) = 1 :=
      (normalizedIntegralPointGroupHom_det_cast G A).trans h
    change
      ((Matrix.GeneralLinearGroup.det
        (normalizedIntegralPointGroupHom G A) : ℤˣ) : ℤ) = 1
    exact_mod_cast hcast

/-- The determinant-one part of the normalized integral point group. -/
abbrev normalizedIntegralOrientationPointGroup
    (G : CrystallographicGroup 2) :=
  (normalizedIntegralPointGroupDet G).ker

/-- The determinant-one normalized integral point group is finite. -/
theorem normalizedIntegralOrientationPointGroup_finite
    (G : CrystallographicGroup 2) :
    Finite (normalizedIntegralOrientationPointGroup G) := by
  letI : Finite (normalizedLinearPartHom G).range :=
    Set.finite_coe_iff.mpr (normalizedLinearPart_range_finite G)
  infer_instance

/--
The determinant-one isometric and normalized integral point groups are
equivalent.
-/
noncomputable def isometricOrientationEquivNormalizedIntegral
    (G : CrystallographicGroup 2) :
    (pointGroupDetHom G).ker ≃*
      normalizedIntegralOrientationPointGroup G := by
  let f :
      (pointGroupDetHom G).ker →*
        normalizedIntegralOrientationPointGroup G :=
    { toFun := fun A =>
        ⟨isometricPointGroupEquivNormalized G A.1,
          by
            apply
              (normalizedIntegralPointGroupDet_eq_one_iff G
                (isometricPointGroupEquivNormalized G A.1)).mpr
            rw [isometricToNormalizedPointGroup_det G A.1]
            have hval := congrArg Units.val A.property
            simpa [pointGroupDetHom, planarLinearIsometryDet,
              LinearEquiv.coe_det] using hval⟩
      map_one' := by
        apply Subtype.ext
        exact map_one (isometricPointGroupEquivNormalized G)
      map_mul' := by
        intro A B
        apply Subtype.ext
        exact
          map_mul (isometricPointGroupEquivNormalized G) A.1 B.1 }
  apply MulEquiv.ofBijective f
  constructor
  · intro A B hAB
    apply Subtype.ext
    apply (isometricPointGroupEquivNormalized G).injective
    exact congrArg Subtype.val hAB
  · intro A
    let B : (isometricLinearPartHom G).range :=
      (isometricPointGroupEquivNormalized G).symm A.1
    have hBA : isometricPointGroupEquivNormalized G B = A.1 :=
      (isometricPointGroupEquivNormalized G).apply_symm_apply A.1
    have hdetA :
        LinearMap.det (A.1.1 : E 2 →ₗ[ℝ] E 2) = 1 :=
      (normalizedIntegralPointGroupDet_eq_one_iff G A.1).mp A.property
    have hdetB :
        LinearMap.det
            (B.1.toLinearEquiv : E 2 →ₗ[ℝ] E 2) = 1 := by
      have hdet := isometricToNormalizedPointGroup_det G B
      rw [hBA] at hdet
      exact hdet.symm.trans hdetA
    let C : (pointGroupDetHom G).ker :=
      ⟨B, by
        apply Units.ext
        simpa [pointGroupDetHom, planarLinearIsometryDet,
          LinearEquiv.coe_det] using hdetB⟩
    refine ⟨C, ?_⟩
    apply Subtype.ext
    exact hBA

/-- The determinant-one normalized integral point group is cyclic. -/
theorem normalizedIntegralOrientationPointGroup_isCyclic
    (G : CrystallographicGroup 2) :
    IsCyclic (normalizedIntegralOrientationPointGroup G) :=
  (isometricOrientationEquivNormalizedIntegral G).isCyclic.mp
    (pointGroupDetKernel_isCyclic G)

/-- Its cardinality is one of the five crystallographic rotation orders. -/
theorem normalizedIntegralOrientationPointGroup_card_cases
    (G : CrystallographicGroup 2) :
    Nat.card (normalizedIntegralOrientationPointGroup G) = 1 ∨
      Nat.card (normalizedIntegralOrientationPointGroup G) = 2 ∨
        Nat.card (normalizedIntegralOrientationPointGroup G) = 3 ∨
          Nat.card (normalizedIntegralOrientationPointGroup G) = 4 ∨
            Nat.card (normalizedIntegralOrientationPointGroup G) = 6 := by
  have hcard :
      Nat.card (normalizedIntegralOrientationPointGroup G) =
        Nat.card (orientationPreservingPointGroup G) := by
    rw [Nat.card_congr
      (isometricOrientationEquivNormalizedIntegral G).toEquiv.symm,
      Nat.card_congr
        (pointGroupDetKernelEquivOrientationPreserving G).toEquiv]
  rw [hcard]
  exact orientationPreservingPointGroup_card_cases G

/--
When the rotation subgroup has order three, four, or six, it has a generator
whose integral trace is one of the three elliptic values.
-/
theorem normalizedIntegralOrientation_exists_generator_trace_middle
    (G : CrystallographicGroup 2)
    (hcard :
      Nat.card (normalizedIntegralOrientationPointGroup G) = 3 ∨
        Nat.card (normalizedIntegralOrientationPointGroup G) = 4 ∨
          Nat.card (normalizedIntegralOrientationPointGroup G) = 6) :
    ∃ r : normalizedIntegralOrientationPointGroup G,
      (∀ x : normalizedIntegralOrientationPointGroup G,
        x ∈ Subgroup.zpowers r) ∧
      ((↑(normalizedIntegralPointGroupHom G r.1) :
          Matrix (Fin 2) (Fin 2) ℤ).trace = -1 ∨
        (↑(normalizedIntegralPointGroupHom G r.1) :
          Matrix (Fin 2) (Fin 2) ℤ).trace = 0 ∨
        (↑(normalizedIntegralPointGroupHom G r.1) :
          Matrix (Fin 2) (Fin 2) ℤ).trace = 1) := by
  letI : Finite (normalizedIntegralOrientationPointGroup G) :=
    normalizedIntegralOrientationPointGroup_finite G
  letI : IsCyclic (normalizedIntegralOrientationPointGroup G) :=
    normalizedIntegralOrientationPointGroup_isCyclic G
  obtain ⟨r, hr⟩ :=
    IsCyclic.exists_generator
      (α := normalizedIntegralOrientationPointGroup G)
  refine ⟨r, hr, ?_⟩
  have horder :
      orderOf r =
        Nat.card (normalizedIntegralOrientationPointGroup G) :=
    orderOf_eq_card_of_forall_mem_zpowers hr
  rcases normalizedIntegralPointGroupHom_trace_cases G r.1 with
    hnegTwo | hnegOne | hzero | hone | htwo
  · have hsq :
        r.1 ^ 2 = 1 :=
      normalizedPointGroup_sq_eq_one_of_integral_trace_extreme
        G r.1 (Or.inl hnegTwo)
    have hsq' : r ^ 2 = 1 := by
      apply Subtype.ext
      exact hsq
    have hdvd : orderOf r ∣ 2 :=
      orderOf_dvd_iff_pow_eq_one.mpr hsq'
    rcases hcard with hc | hc | hc
    · rw [horder.trans hc] at hdvd
      norm_num at hdvd
    · rw [horder.trans hc] at hdvd
      norm_num at hdvd
    · rw [horder.trans hc] at hdvd
      norm_num at hdvd
  · exact Or.inl hnegOne
  · exact Or.inr (Or.inl hzero)
  · exact Or.inr (Or.inr hone)
  · have hsq :
        r.1 ^ 2 = 1 :=
      normalizedPointGroup_sq_eq_one_of_integral_trace_extreme
        G r.1 (Or.inr htwo)
    have hsq' : r ^ 2 = 1 := by
      apply Subtype.ext
      exact hsq
    have hdvd : orderOf r ∣ 2 :=
      orderOf_dvd_iff_pow_eq_one.mpr hsq'
    rcases hcard with hc | hc | hc
    · rw [horder.trans hc] at hdvd
      norm_num at hdvd
    · rw [horder.trans hc] at hdvd
      norm_num at hdvd
    · rw [horder.trans hc] at hdvd
      norm_num at hdvd

/-- A determinant-one normalized point-group element as an element of `SL(2, ℤ)`. -/
def normalizedIntegralOrientationToSL
    (G : CrystallographicGroup 2) :
    normalizedIntegralOrientationPointGroup G →*
      Matrix.SpecialLinearGroup (Fin 2) ℤ where
  toFun A :=
    ⟨↑(normalizedIntegralPointGroupHom G A.1),
      congrArg Units.val A.property⟩
  map_one' := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change
      (↑(normalizedIntegralPointGroupHom G
        (1 : (normalizedLinearPartHom G).range)) :
          Matrix (Fin 2) (Fin 2) ℤ) i j =
        (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
    exact congrArg
      (fun M : Matrix.GeneralLinearGroup (Fin 2) ℤ =>
        (↑M : Matrix (Fin 2) (Fin 2) ℤ) i j)
      (map_one (normalizedIntegralPointGroupHom G))
  map_mul' A B := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change
      (↑(normalizedIntegralPointGroupHom G (A.1 * B.1)) :
          Matrix (Fin 2) (Fin 2) ℤ) i j =
        ((↑(normalizedIntegralPointGroupHom G A.1) :
            Matrix (Fin 2) (Fin 2) ℤ) *
          (↑(normalizedIntegralPointGroupHom G B.1) :
            Matrix (Fin 2) (Fin 2) ℤ)) i j
    exact congrArg
      (fun M : Matrix.GeneralLinearGroup (Fin 2) ℤ =>
        (↑M : Matrix (Fin 2) (Fin 2) ℤ) i j)
      (map_mul (normalizedIntegralPointGroupHom G) A.1 B.1)

theorem coe_normalizedIntegralOrientationToSL
    (G : CrystallographicGroup 2) (A : normalizedIntegralOrientationPointGroup G) :
    ((normalizedIntegralOrientationToSL G A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ) =
      ↑(normalizedIntegralPointGroupHom G A.1) :=
  rfl

/-- The integral representation is faithful. -/
theorem normalizedIntegralPointGroupHom_injective
    (G : CrystallographicGroup 2) :
    Function.Injective (normalizedIntegralPointGroupHom G) := by
  intro A B hAB
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply (standardBasis 2).ext
  intro i
  let vℤ : standardLattice 2 :=
    ⟨standardBasis 2 i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hrestricted :
      normalizedLatticeAutomorphism G A vℤ =
        normalizedLatticeAutomorphism G B vℤ := by
    rw [← normalizedIntegralPointGroupHom_toLinearEquiv G A,
      ← normalizedIntegralPointGroupHom_toLinearEquiv G B, hAB]
  exact congrArg Subtype.val hrestricted

/-- The special-linear representation of the orientation subgroup is faithful. -/
theorem normalizedIntegralOrientationToSL_injective
    (G : CrystallographicGroup 2) :
    Function.Injective (normalizedIntegralOrientationToSL G) := by
  intro A B hAB
  apply Subtype.ext
  apply normalizedIntegralPointGroupHom_injective G
  apply Units.ext
  exact congrArg Subtype.val hAB

end

end Submission.Catalogue
