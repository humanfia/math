import Submission.WallpaperNormalForm

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open Matrix
open scoped MatrixGroups

namespace IntegralTorusCocycle

variable {P Q : Type*} [Group P] [Group Q]

/--
The finite affine-extension data viewed without reference to the particular
type used for its point group.
-/
def graph (κ : IntegralTorusCocycle P) :
    Set (GL (Fin 2) ℤ × standardTorus 2) :=
  Set.range fun A => (κ.matrix A, κ A)

/-- Pointwise equality of the representation and residue gives equality of graphs. -/
theorem graph_eq_of_pointwise_eq
    (κ eta : IntegralTorusCocycle P)
    (hmatrix : κ.matrix = eta.matrix)
    (hresidue : ∀ A, κ A = eta A) :
    κ.graph = eta.graph := by
  change
    Set.range (fun A => (κ.matrix A, κ A)) =
      Set.range (fun A => (eta.matrix A, eta A))
  apply congrArg Set.range
  funext A
  exact Prod.ext (DFunLike.congr_fun hmatrix A) (hresidue A)

/-- A zero residue on a generator gives zero residue on every natural power. -/
theorem residue_pow_eq_zero
    (κ : IntegralTorusCocycle P) (r : P)
    (hr : κ r = 0) (n : ℕ) :
    κ (r ^ n) = 0 := by
  induction n with
  | zero =>
      simpa using κ.residue_one
  | succ n ih =>
      rw [pow_succ, κ.residue_mul, ih, hr, map_zero, add_zero]

/-- A zero residue on a generator gives zero residue on every integer power. -/
theorem residue_zpow_eq_zero
    (κ : IntegralTorusCocycle P) (r : P)
    (hr : κ r = 0) (n : ℤ) :
    κ (r ^ n) = 0 := by
  cases n with
  | ofNat n =>
      simpa using κ.residue_pow_eq_zero r hr n
  | negSucc n =>
      rw [zpow_negSucc]
      exact
        κ.apply_inv_eq_zero_of_apply_eq_zero
          (r ^ (n + 1)) (κ.residue_pow_eq_zero r hr (n + 1))

private theorem canonicalCyclicData_graph_subset
    (κ : IntegralTorusCocycle P)
    (eta : IntegralTorusCocycle Q)
    (R : Matrix (Fin 2) (Fin 2) ℤ)
    (hκ : CanonicalCyclicData κ R)
    (heta : CanonicalCyclicData eta R) :
    κ.graph ⊆ eta.graph := by
  rcases hκ with ⟨r, hrCover, hrMatrix, hrResidue⟩
  rcases heta with ⟨r', hr'Cover, hr'Matrix, hr'Residue⟩
  rintro _ ⟨A, rfl⟩
  obtain ⟨n, hn⟩ :=
    Subgroup.mem_zpowers_iff.mp (hrCover A)
  rw [← hn]
  refine ⟨r' ^ n, ?_⟩
  apply Prod.ext
  · have hgenerator : κ.matrix r = eta.matrix r' := by
      apply Units.ext
      exact hrMatrix.trans hr'Matrix.symm
    change eta.matrix (r' ^ n) = κ.matrix (r ^ n)
    simp only [map_zpow, hgenerator]
  · change eta (r' ^ n) = κ (r ^ n)
    rw [eta.residue_zpow_eq_zero r' hr'Residue,
      κ.residue_zpow_eq_zero r hrResidue]

/-- Canonical cyclic data with the same matrix has the same cocycle graph. -/
theorem canonicalCyclicData_graph_eq
    (κ : IntegralTorusCocycle P)
    (eta : IntegralTorusCocycle Q)
    (R : Matrix (Fin 2) (Fin 2) ℤ)
    (hκ : CanonicalCyclicData κ R)
    (heta : CanonicalCyclicData eta R) :
    κ.graph = eta.graph :=
  Set.Subset.antisymm
    (canonicalCyclicData_graph_subset κ eta R hκ heta)
    (canonicalCyclicData_graph_subset eta κ R heta hκ)

private theorem canonicalDihedralData_graph_subset
    (κ : IntegralTorusCocycle P)
    (eta : IntegralTorusCocycle Q)
    (R S : Matrix (Fin 2) (Fin 2) ℤ)
    (residueCondition : standardTorus 2 → Prop)
    (hcondition :
      ∀ t u, residueCondition t → residueCondition u → t = u)
    (hκ : CanonicalDihedralData κ R S residueCondition)
    (heta : CanonicalDihedralData eta R S residueCondition) :
    κ.graph ⊆ eta.graph := by
  rcases hκ with
    ⟨r, s, hcover, hrMatrix, hsMatrix, hrResidue, hsResidue⟩
  rcases heta with
    ⟨r', s', hcover', hr'Matrix, hs'Matrix, hr'Residue,
      hs'Residue⟩
  have hrGenerator : κ.matrix r = eta.matrix r' := by
    apply Units.ext
    exact hrMatrix.trans hr'Matrix.symm
  have hsGenerator : κ.matrix s = eta.matrix s' := by
    apply Units.ext
    exact hsMatrix.trans hs'Matrix.symm
  have hsResidueEq : κ s = eta s' :=
    hcondition (κ s) (eta s') hsResidue hs'Residue
  rintro _ ⟨A, rfl⟩
  rcases hcover A with hrotation | ⟨k, hk, rfl⟩
  · obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hrotation
    rw [← hn]
    refine ⟨r' ^ n, ?_⟩
    apply Prod.ext
    · change eta.matrix (r' ^ n) = κ.matrix (r ^ n)
      simp only [map_zpow, hrGenerator]
    · change eta (r' ^ n) = κ (r ^ n)
      rw [eta.residue_zpow_eq_zero r' hr'Residue,
        κ.residue_zpow_eq_zero r hrResidue]
  · obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hk
    rw [← hn]
    refine ⟨s' * r' ^ n, ?_⟩
    apply Prod.ext
    · change
        eta.matrix (s' * r' ^ n) = κ.matrix (s * r ^ n)
      simp only [map_mul, map_zpow, hsGenerator, hrGenerator]
    · change eta (s' * r' ^ n) = κ (s * r ^ n)
      rw [eta.residue_mul, κ.residue_mul,
        eta.residue_zpow_eq_zero r' hr'Residue,
        κ.residue_zpow_eq_zero r hrResidue,
        map_zero, add_zero, hsResidueEq]
      simp

/--
Canonical dihedral data has a unique cocycle graph whenever its reflection
residue condition singles out one torus point.
-/
theorem canonicalDihedralData_graph_eq
    (κ : IntegralTorusCocycle P)
    (eta : IntegralTorusCocycle Q)
    (R S : Matrix (Fin 2) (Fin 2) ℤ)
    (residueCondition : standardTorus 2 → Prop)
    (hcondition :
      ∀ t u, residueCondition t → residueCondition u → t = u)
    (hκ : CanonicalDihedralData κ R S residueCondition)
    (heta : CanonicalDihedralData eta R S residueCondition) :
    κ.graph = eta.graph :=
  Set.Subset.antisymm
    (canonicalDihedralData_graph_subset
      κ eta R S residueCondition hcondition hκ heta)
    (canonicalDihedralData_graph_subset
      eta κ R S residueCondition hcondition heta hκ)

end IntegralTorusCocycle

/--
A gauge-equivalent cocycle has the same graph as the explicitly
coordinate-conjugated and shifted crystallographic cocycle.
-/
theorem IsGaugeEquivalentCocycle.graph_eq
    {G : CrystallographicGroup 2}
    {κ : IntegralTorusCocycle (normalizedLinearPartHom G).range}
    (hκ : IsGaugeEquivalentCocycle G κ) :
    κ.graph =
      (((IntegralTorusCocycle.ofCrystallographicGroup G).conjugateCoordinates hκ.γ).shift hκ.c₀ hκ.c₁).graph := by
  apply IntegralTorusCocycle.graph_eq_of_pointwise_eq
  · rw [IntegralTorusCocycle.shift_matrix]
    exact hκ.matrix_eq
  · exact hκ.residue_eq

/--
Except for the harmless two-axis presentation used by `pmg`, a catalogue
row determines one cocycle graph.
-/
theorem WallpaperCode.canonicalData_graph_eq_of_ne_pmg
    {P Q : Type*} [Group P] [Group Q]
    (code : WallpaperCode)
    (κ : IntegralTorusCocycle P)
    (eta : IntegralTorusCocycle Q)
    (hcode : code ≠ .pmg)
    (hκ : code.CanonicalData κ)
    (heta : code.CanonicalData eta) :
    κ.graph = eta.graph := by
  cases code with
  | p1 =>
      exact
        IntegralTorusCocycle.canonicalCyclicData_graph_eq
          κ eta 1 hκ heta
  | p2 =>
      exact
        IntegralTorusCocycle.canonicalCyclicData_graph_eq
          κ eta integralRotationTwoMatrix hκ heta
  | p3 =>
      exact
        IntegralTorusCocycle.canonicalCyclicData_graph_eq
          κ eta integralRotationThreeMatrix hκ heta
  | p4 =>
      exact
        IntegralTorusCocycle.canonicalCyclicData_graph_eq
          κ eta integralRotationFourMatrix hκ heta
  | p6 =>
      exact
        IntegralTorusCocycle.canonicalCyclicData_graph_eq
          κ eta integralRotationSixMatrix hκ heta
  | pm =>
      exact
        IntegralTorusCocycle.canonicalDihedralData_graph_eq
          κ eta 1 splitIntegralReflectionMatrix
          (· = standardTorusHalfPoint 0 0)
          (by
            intro t u ht hu
            exact ht.trans hu.symm)
          hκ heta
  | pg =>
      exact
        IntegralTorusCocycle.canonicalDihedralData_graph_eq
          κ eta 1 splitIntegralReflectionMatrix
          (· = standardTorusHalfPoint 1 0)
          (by
            intro t u ht hu
            exact ht.trans hu.symm)
          hκ heta
  | cm =>
      exact
        IntegralTorusCocycle.canonicalDihedralData_graph_eq
          κ eta 1 nonsplitIntegralReflectionMatrix
          (· = 0)
          (by
            intro t u ht hu
            exact ht.trans hu.symm)
          hκ heta
  | pmm =>
      exact
        IntegralTorusCocycle.canonicalDihedralData_graph_eq
          κ eta integralRotationTwoMatrix splitIntegralReflectionMatrix
          (· = standardTorusHalfPoint 0 0)
          (by
            intro t u ht hu
            exact ht.trans hu.symm)
          hκ heta
  | pmg =>
      exact (hcode rfl).elim
  | pgg =>
      exact
        IntegralTorusCocycle.canonicalDihedralData_graph_eq
          κ eta integralRotationTwoMatrix splitIntegralReflectionMatrix
          (· = standardTorusHalfPoint 1 1)
          (by
            intro t u ht hu
            exact ht.trans hu.symm)
          hκ heta
  | cmm =>
      exact
        IntegralTorusCocycle.canonicalDihedralData_graph_eq
          κ eta integralRotationTwoMatrix nonsplitIntegralReflectionMatrix
          (· = 0)
          (by
            intro t u ht hu
            exact ht.trans hu.symm)
          hκ heta
  | p3m1 =>
      exact
        IntegralTorusCocycle.canonicalDihedralData_graph_eq
          κ eta integralRotationThreeMatrix
          nonsplitIntegralReflectionMatrix (· = 0)
          (by
            intro t u ht hu
            exact ht.trans hu.symm)
          hκ heta
  | p31m =>
      exact
        IntegralTorusCocycle.canonicalDihedralData_graph_eq
          κ eta integralRotationThreeMatrix
          oddHexagonalReflectionMatrix (· = 0)
          (by
            intro t u ht hu
            exact ht.trans hu.symm)
          hκ heta
  | p4m =>
      exact
        IntegralTorusCocycle.canonicalDihedralData_graph_eq
          κ eta integralRotationFourMatrix splitIntegralReflectionMatrix
          (· = standardTorusHalfPoint 0 0)
          (by
            intro t u ht hu
            exact ht.trans hu.symm)
          hκ heta
  | p4g =>
      exact
        IntegralTorusCocycle.canonicalDihedralData_graph_eq
          κ eta integralRotationFourMatrix splitIntegralReflectionMatrix
          (· = standardTorusHalfPoint 1 1)
          (by
            intro t u ht hu
            exact ht.trans hu.symm)
          hκ heta
  | p6m =>
      exact
        IntegralTorusCocycle.canonicalDihedralData_graph_eq
          κ eta integralRotationSixMatrix
          nonsplitIntegralReflectionMatrix (· = 0)
          (by
            intro t u ht hu
            exact ht.trans hu.symm)
          hκ heta

end

end Submission.Catalogue
