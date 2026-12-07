import Submission.AffineInvariants

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open scoped MatrixGroups

/-- Coordinate formula for a torus displacement by an integral matrix. -/
theorem torusDisplacement_standardTorusPoint
    (M : Matrix (Fin 2) (Fin 2) ℤ) (x y : ℝ) :
    standardTorusPoint x y -
          integralMatrixTorusMap M (standardTorusPoint x y) =
      standardTorusPoint
        (x - ((M 0 0 : ℝ) * x + (M 0 1 : ℝ) * y))
        (y - ((M 1 0 : ℝ) * x + (M 1 1 : ℝ) * y)) := by
  have hmap :
      integralMatrixTorusMap M (standardTorusPoint x y) =
        standardTorusPoint
          ((M 0 0 : ℝ) * x + (M 0 1 : ℝ) * y)
          ((M 1 0 : ℝ) * x + (M 1 1 : ℝ) * y) := by
    simpa only [standardTorusPoint] using
      integralMatrixTorusMap_planeVector M x y
  rw [sub_eq_add_neg, hmap, standardTorusPoint_neg,
    standardTorusPoint_add]
  apply congrArg₂ standardTorusPoint <;> ring

/-- A torus point with zero first coordinate cannot have first half-coordinate. -/
theorem standardTorusPoint_zero_left_ne_halfPoint
    (y : ℝ) (j : Fin 2) :
    standardTorusPoint 0 y ≠ standardTorusHalfPoint 1 j := by
  intro h
  obtain ⟨m, _, hm, _⟩ :=
    (standardTorusMk_planeVector_eq_iff
      0 y (1 / 2) (((j : ℕ) : ℝ) / 2)).mp
      (by simpa [standardTorusHalfPoint, standardTorusPoint] using h)
  have hm' : (2 * m : ℤ) = -1 := by
    exact_mod_cast
      (by norm_num at hm ⊢; linarith :
        (2 * (m : ℝ)) = -1)
  omega

/-- A torus point with zero second coordinate cannot have second half-coordinate. -/
theorem standardTorusPoint_zero_right_ne_halfPoint
    (x : ℝ) (i : Fin 2) :
    standardTorusPoint x 0 ≠ standardTorusHalfPoint i 1 := by
  intro h
  obtain ⟨_, n, _, hn⟩ :=
    (standardTorusMk_planeVector_eq_iff
      x 0 (((i : ℕ) : ℝ) / 2) (1 / 2)).mp
      (by simpa [standardTorusHalfPoint, standardTorusPoint] using h)
  have hn' : (2 * n : ℤ) = -1 := by
    exact_mod_cast
      (by norm_num at hn ⊢; linarith :
        (2 * (n : ℝ)) = -1)
  omega

/-- The split reflection cannot realize a half-step along its fixed axis. -/
theorem not_exists_splitReflection_displacement_halfPoint
    (j : Fin 2) :
    ¬ ∃ t : standardTorus 2,
      t -
          integralMatrixTorusMap splitIntegralReflectionMatrix t =
        standardTorusHalfPoint 1 j := by
  rintro ⟨t, ht⟩
  obtain ⟨x, y, rfl⟩ := standardTorus_exists_planeVector_rep t
  change
    standardTorusPoint x y -
        integralMatrixTorusMap splitIntegralReflectionMatrix
          (standardTorusPoint x y) =
      standardTorusHalfPoint 1 j at ht
  have hcoords :
      standardTorusPoint 0 (2 * y) =
        standardTorusHalfPoint 1 j := by
    simpa [torusDisplacement_standardTorusPoint,
      splitIntegralReflectionMatrix, two_mul] using ht
  exact standardTorusPoint_zero_left_ne_halfPoint (2 * y) j hcoords

/-- The perpendicular split reflection cannot realize a half-step on both axes. -/
theorem not_exists_splitRotationTwoReflection_displacement_halfPoint :
    ¬ ∃ t : standardTorus 2,
      t -
          integralMatrixTorusMap
            (splitIntegralReflectionMatrix * integralRotationTwoMatrix) t =
        standardTorusHalfPoint 1 1 := by
  rintro ⟨t, ht⟩
  obtain ⟨x, y, rfl⟩ := standardTorus_exists_planeVector_rep t
  change
    standardTorusPoint x y -
        integralMatrixTorusMap
          (splitIntegralReflectionMatrix * integralRotationTwoMatrix)
          (standardTorusPoint x y) =
      standardTorusHalfPoint 1 1 at ht
  have hcoords :
      standardTorusPoint (2 * x) 0 =
        standardTorusHalfPoint 1 1 := by
    simpa [torusDisplacement_standardTorusPoint,
      splitIntegralReflectionMatrix, integralRotationTwoMatrix,
      Matrix.mul_apply, Fin.sum_univ_two, two_mul] using ht
  exact standardTorusPoint_zero_right_ne_halfPoint (2 * x) 1 hcoords

/-- The perpendicular split reflection does realize a half-step on its moving axis. -/
theorem exists_splitRotationTwoReflection_displacement_halfPoint :
    ∃ t : standardTorus 2,
      t -
          integralMatrixTorusMap
            (splitIntegralReflectionMatrix * integralRotationTwoMatrix) t =
        standardTorusHalfPoint 1 0 := by
  refine ⟨standardTorusPoint (1 / 4) 0, ?_⟩
  rw [torusDisplacement_standardTorusPoint]
  norm_num [
    splitIntegralReflectionMatrix, integralRotationTwoMatrix,
    Matrix.mul_apply, Fin.sum_univ_two, standardTorusHalfPoint]

/-- One diagonal square reflection realizes the diagonal half-residue. -/
theorem exists_splitRotationFourReflection_displacement_halfPoint :
    ∃ t : standardTorus 2,
      t -
          integralMatrixTorusMap
            (splitIntegralReflectionMatrix * integralRotationFourMatrix) t =
        standardTorusHalfPoint 1 1 := by
  refine ⟨standardTorusPoint (1 / 4) (1 / 4), ?_⟩
  rw [torusDisplacement_standardTorusPoint]
  norm_num [
    splitIntegralReflectionMatrix, integralRotationFourMatrix,
    Matrix.mul_apply, Fin.sum_univ_two, standardTorusHalfPoint]

/-- The other diagonal square reflection realizes the same diagonal half-residue modulo `ℤ²`. -/
theorem exists_splitRotationFourCubeReflection_displacement_halfPoint :
    ∃ t : standardTorus 2,
      t -
          integralMatrixTorusMap
            (splitIntegralReflectionMatrix *
              integralRotationFourMatrix ^ 3) t =
        standardTorusHalfPoint 1 1 := by
  refine ⟨standardTorusPoint (1 / 4) (-1 / 4), ?_⟩
  rw [torusDisplacement_standardTorusPoint]
  simp only [splitIntegralReflectionMatrix,
    integralRotationFourMatrix, Matrix.mul_apply, Fin.sum_univ_two,
    pow_succ]
  norm_num [standardTorusHalfPoint]
  apply
    (standardTorusMk_planeVector_eq_iff
      (1 / 2) (-(1 / 2)) (1 / 2) (1 / 2)).mpr
  exact ⟨0, -1, by norm_num, by norm_num⟩

/-- The axial reflection after a square of the quarter-turn is perpendicular. -/
theorem not_exists_splitRotationFourSquareReflection_displacement_halfPoint :
    ¬ ∃ t : standardTorus 2,
      t -
          integralMatrixTorusMap
            (splitIntegralReflectionMatrix *
              integralRotationFourMatrix ^ 2) t =
        standardTorusHalfPoint 1 1 := by
  have hmatrix :
      splitIntegralReflectionMatrix * integralRotationFourMatrix ^ 2 =
        splitIntegralReflectionMatrix * integralRotationTwoMatrix := by
    decide
  rw [hmatrix]
  exact
    not_exists_splitRotationTwoReflection_displacement_halfPoint

namespace EuclideanCocycleRealization

variable {P : Type*} [Group P]

/--
The fixed-point-lift predicate can be evaluated entirely on the standard
coordinate torus: a lift exists exactly when its cocycle value is a
displacement `t - A t`.
-/
theorem hasFixedPointResidue_iff_torusDisplacement
    (R : EuclideanCocycleRealization P) (A : P) :
    R.HasFixedPointResidue A ↔
      ∃ t : standardTorus 2,
        t -
            integralMatrixTorusMap
              (R.cocycle.matrix A : Matrix (Fin 2) (Fin 2) ℤ) t =
          R.cocycle A := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨standardTorusMk 2 (R.coordinates x), ?_⟩
    simpa only [map_sub, R.translationResidue_linear] using hx
  · rintro ⟨t, ht⟩
    obtain ⟨y, rfl⟩ :=
      QuotientAddGroup.mk'_surjective
        (standardLattice 2).toAddSubgroup t
    change
      standardTorusMk 2 y -
          integralMatrixTorusMap
            (R.cocycle.matrix A : Matrix (Fin 2) (Fin 2) ℤ)
            (standardTorusMk 2 y) =
        R.cocycle A at ht
    refine ⟨R.coordinates.symm y, ?_⟩
    change
      standardTorusMk 2
          (R.coordinates
            (R.coordinates.symm y -
              R.linear A (R.coordinates.symm y))) =
        R.cocycle A
    rw [map_sub, R.coordinates.apply_symm_apply, map_sub,
      R.translationResidue_linear, R.coordinates.apply_symm_apply]
    exact ht

end EuclideanCocycleRealization

/-- The fixed-point-bearing point-group elements of `pg`. -/
def pgFixed : DihedralGroup 1 → Prop
  | .r _ => True
  | .sr _ => False

/--
The canonical cyclic matrix representation sends a natural residue class to
the corresponding natural power of its chosen generator.
-/
@[simp]
theorem cyclicMatrixHom_ofAdd_nat
    (n : ℕ) (A : GL (Fin 2) ℤ) (hA : orderOf A = n) (k : ℕ) :
    cyclicMatrixHom n A hA
        (Multiplicative.ofAdd (k : ZMod n)) =
      A ^ k := by
  rw [show
    Multiplicative.ofAdd (k : ZMod n) =
        (Multiplicative.ofAdd (1 : ZMod n)) ^ k by
      change (k : ZMod n) = k • (1 : ZMod n)
      simp]
  rw [map_pow, cyclicMatrixHom_generator]

@[simp]
theorem cyclicMatrixHom_four_two :
    cyclicMatrixHom 4 integralRotationFourGL
        orderOf_integralRotationFourGL
        (Multiplicative.ofAdd 2) =
      integralRotationFourGL ^ 2 := by
  simpa using
    cyclicMatrixHom_ofAdd_nat 4 integralRotationFourGL
      orderOf_integralRotationFourGL 2

@[simp]
theorem cyclicMatrixHom_four_three :
    cyclicMatrixHom 4 integralRotationFourGL
        orderOf_integralRotationFourGL
        (Multiplicative.ofAdd 3) =
      integralRotationFourGL ^ 3 := by
  simpa using
    cyclicMatrixHom_ofAdd_nat 4 integralRotationFourGL
      orderOf_integralRotationFourGL 3

/-- In the `pg` realization only the identity linear part has a fixed-point lift. -/
theorem pgRealization_hasFixedPointResidue_iff
    (A : DihedralGroup 1) :
    pgRealization.HasFixedPointResidue A ↔ pgFixed A := by
  cases A with
  | r i =>
      fin_cases i
      constructor
      · intro
        trivial
      · intro
        apply pgRealization.hasFixedPointResidue_of_cocycle_eq_zero
        rfl
  | sr i =>
      fin_cases i
      constructor
      · intro h
        apply False.elim
        apply not_exists_splitReflection_displacement_halfPoint 0
        have htorus :=
          (pgRealization.hasFixedPointResidue_iff_torusDisplacement
            (DihedralGroup.sr 0)).mp h
        simpa [pgRealization, pgIntegralTorusCocycle,
          dihedralHalfPointCocycle, dihedralReflectionResidueCocycle,
          dihedralOneSplitMatrixHom, standardTorusHalfPoint] using htorus
      · intro h
        exact False.elim h

/-- The `pg` representative has one fixed-point-bearing linear part. -/
theorem pgRealization_fixedPointLiftCount :
    fixedPointLiftCount pgRealization.extensionSubgroup = 1 := by
  let e :
      {A : DihedralGroup 1 // pgRealization.HasFixedPointResidue A} ≃
        {A : DihedralGroup 1 // pgFixed A} :=
    Equiv.subtypeEquiv (Equiv.refl _) fun A =>
      pgRealization_hasFixedPointResidue_iff A
  calc
    fixedPointLiftCount pgRealization.extensionSubgroup =
        Nat.card
          {A : DihedralGroup 1 //
            pgRealization.HasFixedPointResidue A} :=
      pgRealization.fixedPointLiftCount_extensionSubgroup
    _ = Nat.card {A : DihedralGroup 1 // pgFixed A} :=
      Nat.card_congr e
    _ = 1 := by
      letI : DecidablePred pgFixed := fun A =>
        match A with
        | .r _ => isTrue trivial
        | .sr _ => isFalse id
      rw [Nat.card_eq_fintype_card]
      decide

/-- The fixed-point-bearing point-group elements of `pmg`. -/
def pmgFixed : DihedralGroup 2 → Prop
  | .r _ => True
  | .sr i => i = 1

/-- In `pmg`, both rotations and exactly one of the two reflection cosets have fixed lifts. -/
theorem pmgRealization_hasFixedPointResidue_iff
    (A : DihedralGroup 2) :
    pmgRealization.HasFixedPointResidue A ↔ pmgFixed A := by
  cases A with
  | r i =>
      fin_cases i <;>
        constructor
      · intro
        trivial
      · intro
        apply pmgRealization.hasFixedPointResidue_of_cocycle_eq_zero
        rfl
      · intro
        trivial
      · intro
        apply pmgRealization.hasFixedPointResidue_of_cocycle_eq_zero
        rfl
  | sr i =>
      fin_cases i
      · constructor
        · intro h
          apply False.elim
          apply not_exists_splitReflection_displacement_halfPoint 0
          have htorus :=
            (pmgRealization.hasFixedPointResidue_iff_torusDisplacement
              (DihedralGroup.sr 0)).mp h
          simpa [pmgRealization, pmgIntegralTorusCocycle,
            dihedralHalfPointCocycle, dihedralReflectionResidueCocycle,
            dihedralTwoSplitMatrixHom, standardTorusHalfPoint] using htorus
        · intro h
          exfalso
          exact (by decide : (0 : ZMod 2) ≠ 1) h
      · constructor
        · intro
          rfl
        · intro
          apply
            (pmgRealization.hasFixedPointResidue_iff_torusDisplacement
              (DihedralGroup.sr 1)).mpr
          simpa [pmgRealization, pmgIntegralTorusCocycle,
            dihedralHalfPointCocycle, dihedralReflectionResidueCocycle,
            dihedralTwoSplitMatrixHom, dihedralMatrixHom,
            dihedralHomOfCyclic,
            standardTorusHalfPoint] using
              exists_splitRotationTwoReflection_displacement_halfPoint

/-- The `pmg` representative has three fixed-point-bearing linear parts. -/
theorem pmgRealization_fixedPointLiftCount :
    fixedPointLiftCount pmgRealization.extensionSubgroup = 3 := by
  let e :
      {A : DihedralGroup 2 // pmgRealization.HasFixedPointResidue A} ≃
        {A : DihedralGroup 2 // pmgFixed A} :=
    Equiv.subtypeEquiv (Equiv.refl _) fun A =>
      pmgRealization_hasFixedPointResidue_iff A
  calc
    fixedPointLiftCount pmgRealization.extensionSubgroup =
        Nat.card
          {A : DihedralGroup 2 //
            pmgRealization.HasFixedPointResidue A} :=
      pmgRealization.fixedPointLiftCount_extensionSubgroup
    _ = Nat.card {A : DihedralGroup 2 // pmgFixed A} :=
      Nat.card_congr e
    _ = 3 := by
      letI : DecidablePred pmgFixed := fun A =>
        match A with
        | .r _ => isTrue trivial
        | .sr i => by
            change Decidable (i = 1)
            infer_instance
      rw [Nat.card_eq_fintype_card]
      decide

/-- The fixed-point-bearing point-group elements of `pgg`. -/
def pggFixed : DihedralGroup 2 → Prop
  | .r _ => True
  | .sr _ => False

/-- In `pgg`, exactly the two orientation-preserving linear parts have fixed lifts. -/
theorem pggRealization_hasFixedPointResidue_iff
    (A : DihedralGroup 2) :
    pggRealization.HasFixedPointResidue A ↔ pggFixed A := by
  cases A with
  | r i =>
      fin_cases i <;>
        constructor
      · intro
        trivial
      · intro
        apply pggRealization.hasFixedPointResidue_of_cocycle_eq_zero
        rfl
      · intro
        trivial
      · intro
        apply pggRealization.hasFixedPointResidue_of_cocycle_eq_zero
        rfl
  | sr i =>
      fin_cases i
      · constructor
        · intro h
          apply False.elim
          apply not_exists_splitReflection_displacement_halfPoint 1
          have htorus :=
            (pggRealization.hasFixedPointResidue_iff_torusDisplacement
              (DihedralGroup.sr 0)).mp h
          simpa [pggRealization, pggIntegralTorusCocycle,
            dihedralHalfPointCocycle, dihedralReflectionResidueCocycle,
            dihedralTwoSplitMatrixHom, standardTorusHalfPoint] using htorus
        · intro h
          exact False.elim h
      · constructor
        · intro h
          apply False.elim
          apply
            not_exists_splitRotationTwoReflection_displacement_halfPoint
          have htorus :=
            (pggRealization.hasFixedPointResidue_iff_torusDisplacement
              (DihedralGroup.sr 1)).mp h
          simpa [pggRealization, pggIntegralTorusCocycle,
            dihedralHalfPointCocycle, dihedralReflectionResidueCocycle,
            dihedralTwoSplitMatrixHom, dihedralMatrixHom,
            dihedralHomOfCyclic,
            standardTorusHalfPoint] using htorus
        · intro h
          exact False.elim h

/-- The `pgg` representative has two fixed-point-bearing linear parts. -/
theorem pggRealization_fixedPointLiftCount :
    fixedPointLiftCount pggRealization.extensionSubgroup = 2 := by
  let e :
      {A : DihedralGroup 2 // pggRealization.HasFixedPointResidue A} ≃
        {A : DihedralGroup 2 // pggFixed A} :=
    Equiv.subtypeEquiv (Equiv.refl _) fun A =>
      pggRealization_hasFixedPointResidue_iff A
  calc
    fixedPointLiftCount pggRealization.extensionSubgroup =
        Nat.card
          {A : DihedralGroup 2 //
            pggRealization.HasFixedPointResidue A} :=
      pggRealization.fixedPointLiftCount_extensionSubgroup
    _ = Nat.card {A : DihedralGroup 2 // pggFixed A} :=
      Nat.card_congr e
    _ = 2 := by
      letI : DecidablePred pggFixed := fun A =>
        match A with
        | .r _ => isTrue trivial
        | .sr _ => isFalse id
      rw [Nat.card_eq_fintype_card]
      decide

/-- The fixed-point-bearing point-group elements of `p4g`. -/
def p4gFixed : DihedralGroup 4 → Prop
  | .r _ => True
  | .sr i => i = 1 ∨ i = 3

/-- In `p4g`, every rotation and the two diagonal reflection types have fixed lifts. -/
theorem p4gRealization_hasFixedPointResidue_iff
    (A : DihedralGroup 4) :
    p4gRealization.HasFixedPointResidue A ↔ p4gFixed A := by
  cases A with
  | r i =>
      fin_cases i <;>
        constructor
      · intro
        trivial
      · intro
        apply p4gRealization.hasFixedPointResidue_of_cocycle_eq_zero
        rfl
      · intro
        trivial
      · intro
        apply p4gRealization.hasFixedPointResidue_of_cocycle_eq_zero
        rfl
      · intro
        trivial
      · intro
        apply p4gRealization.hasFixedPointResidue_of_cocycle_eq_zero
        rfl
      · intro
        trivial
      · intro
        apply p4gRealization.hasFixedPointResidue_of_cocycle_eq_zero
        rfl
  | sr i =>
      fin_cases i
      · constructor
        · intro h
          apply False.elim
          apply not_exists_splitReflection_displacement_halfPoint 1
          have htorus :=
            (p4gRealization.hasFixedPointResidue_iff_torusDisplacement
              (DihedralGroup.sr 0)).mp h
          simpa [p4gRealization, p4gIntegralTorusCocycle,
            dihedralHalfPointCocycle, dihedralReflectionResidueCocycle,
            dihedralFourMatrixHom, standardTorusHalfPoint] using htorus
        · intro h
          exfalso
          rcases h with h | h
          · exact (by decide : (0 : ZMod 4) ≠ 1) h
          · exact (by decide : (0 : ZMod 4) ≠ 3) h
      · constructor
        · intro
          exact Or.inl rfl
        · intro
          apply
            (p4gRealization.hasFixedPointResidue_iff_torusDisplacement
              (DihedralGroup.sr 1)).mpr
          simpa [p4gRealization, p4gIntegralTorusCocycle,
            dihedralHalfPointCocycle, dihedralReflectionResidueCocycle,
            dihedralFourMatrixHom, dihedralMatrixHom,
            dihedralHomOfCyclic,
            standardTorusHalfPoint] using
              exists_splitRotationFourReflection_displacement_halfPoint
      · constructor
        · intro h
          apply False.elim
          apply
            not_exists_splitRotationFourSquareReflection_displacement_halfPoint
          have htorus :=
            (p4gRealization.hasFixedPointResidue_iff_torusDisplacement
              (DihedralGroup.sr 2)).mp h
          simpa [p4gRealization, p4gIntegralTorusCocycle,
            dihedralHalfPointCocycle, dihedralReflectionResidueCocycle,
            dihedralFourMatrixHom, dihedralMatrixHom,
            dihedralHomOfCyclic,
            standardTorusHalfPoint] using htorus
        · intro h
          exfalso
          rcases h with h | h
          · exact (by decide : (2 : ZMod 4) ≠ 1) h
          · exact (by decide : (2 : ZMod 4) ≠ 3) h
      · constructor
        · intro
          exact Or.inr rfl
        · intro
          apply
            (p4gRealization.hasFixedPointResidue_iff_torusDisplacement
              (DihedralGroup.sr 3)).mpr
          simpa [p4gRealization, p4gIntegralTorusCocycle,
            dihedralHalfPointCocycle, dihedralReflectionResidueCocycle,
            dihedralFourMatrixHom, dihedralMatrixHom,
            dihedralHomOfCyclic,
            standardTorusHalfPoint] using
              exists_splitRotationFourCubeReflection_displacement_halfPoint

/-- The `p4g` representative has six fixed-point-bearing linear parts. -/
theorem p4gRealization_fixedPointLiftCount :
    fixedPointLiftCount p4gRealization.extensionSubgroup = 6 := by
  let e :
      {A : DihedralGroup 4 // p4gRealization.HasFixedPointResidue A} ≃
        {A : DihedralGroup 4 // p4gFixed A} :=
    Equiv.subtypeEquiv (Equiv.refl _) fun A =>
      p4gRealization_hasFixedPointResidue_iff A
  calc
    fixedPointLiftCount p4gRealization.extensionSubgroup =
        Nat.card
          {A : DihedralGroup 4 //
            p4gRealization.HasFixedPointResidue A} :=
      p4gRealization.fixedPointLiftCount_extensionSubgroup
    _ = Nat.card {A : DihedralGroup 4 // p4gFixed A} :=
      Nat.card_congr e
    _ = 6 := by
      letI : DecidablePred p4gFixed := fun A =>
        match A with
        | .r _ => isTrue trivial
        | .sr i => by
            change Decidable (i = 1 ∨ i = 3)
            infer_instance
      rw [Nat.card_eq_fintype_card]
      decide

end

end Submission.Catalogue
