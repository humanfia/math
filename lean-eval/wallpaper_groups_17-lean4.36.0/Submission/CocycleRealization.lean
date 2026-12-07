import Submission.WallpaperClassification

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open Matrix
open scoped MatrixGroups

/--
A finite integral torus cocycle realized by genuine Euclidean linear
isometries in a chosen lattice basis.
-/
structure EuclideanCocycleRealization
    (P : Type*) [Group P] where
  basis : Module.Basis (Fin 2) ℝ (E 2)
  cocycle : IntegralTorusCocycle P
  linear : P →* (E 2 ≃ₗᵢ[ℝ] E 2)
  linear_injective : Function.Injective linear
  coordinate_linear :
    ∀ A,
      basisChange basis (standardBasis 2) *
            (linear A).toLinearEquiv *
          (basisChange basis (standardBasis 2))⁻¹ =
        integralGeneralLinearEquiv (cocycle.matrix A)

namespace EuclideanCocycleRealization

variable {P : Type*} [Group P]

/-- The real coordinate map taking the realization lattice to `ℤ²`. -/
def coordinates
    (R : EuclideanCocycleRealization P) :
    E 2 ≃ₗ[ℝ] E 2 :=
  basisChange R.basis (standardBasis 2)

/-- Translation part of a Euclidean motion, expressed in the standard torus. -/
def translationResidue
    (R : EuclideanCocycleRealization P)
    (g : EuclideanIsom 2) : standardTorus 2 :=
  standardTorusMk 2 (R.coordinates (g 0))

/-- Coordinate compatibility before passing to the torus quotient. -/
theorem coordinates_linear
    (R : EuclideanCocycleRealization P)
    (A : P) (v : E 2) :
    R.coordinates (R.linear A v) =
      integralGeneralLinearEquiv (R.cocycle.matrix A)
        (R.coordinates v) := by
  have h :=
    LinearEquiv.congr_fun (R.coordinate_linear A) (R.coordinates v)
  simpa [coordinates] using h

/-- Coordinate compatibility after passing to the standard torus. -/
theorem translationResidue_linear
    (R : EuclideanCocycleRealization P)
    (A : P) (v : E 2) :
    standardTorusMk 2 (R.coordinates (R.linear A v)) =
      integralMatrixTorusMap
        (R.cocycle.matrix A : Matrix (Fin 2) (Fin 2) ℤ)
        (standardTorusMk 2 (R.coordinates v)) := by
  rw [R.coordinates_linear A v,
    standardTorusMk_integralGeneralLinearEquiv]

/-- Translation residues obey the affine multiplication formula. -/
theorem translationResidue_mul
    (R : EuclideanCocycleRealization P)
    (g h : EuclideanIsom 2) (A : P)
    (hg : g.linearIsometryEquiv = R.linear A) :
    R.translationResidue (g * h) =
      R.translationResidue g +
        integralMatrixTorusMap
          (R.cocycle.matrix A : Matrix (Fin 2) (Fin 2) ℤ)
          (R.translationResidue h) := by
  have happly :
      g (h 0) = g.linearIsometryEquiv (h 0) + g 0 := by
    simpa [add_comm] using g.map_vadd (0 : E 2) (h 0)
  change
    standardTorusMk 2 (R.coordinates (g (h 0))) = _
  rw [happly, map_add, map_add, hg,
    R.translationResidue_linear A]
  exact add_comm _ _

/--
The Euclidean motions whose linear part and translation residue are encoded
by the realization cocycle.
-/
def extensionSubgroup
    (R : EuclideanCocycleRealization P) :
    Subgroup (EuclideanIsom 2) where
  carrier := {g |
    ∃ A : P,
      g.linearIsometryEquiv = R.linear A ∧
        R.translationResidue g = R.cocycle A}
  one_mem' := by
    refine ⟨1, ?_, ?_⟩
    · exact (map_one R.linear).symm
    · change standardTorusMk 2 (R.coordinates 0) = R.cocycle 1
      rw [map_zero, map_zero, R.cocycle.residue_one]
  mul_mem' := by
    rintro g h ⟨A, hgLinear, hgResidue⟩
      ⟨B, hhLinear, hhResidue⟩
    refine ⟨A * B, ?_, ?_⟩
    · change
        g.linearIsometryEquiv * h.linearIsometryEquiv =
          R.linear (A * B)
      rw [hgLinear, hhLinear, map_mul]
    · rw [R.translationResidue_mul g h A hgLinear,
        hgResidue, hhResidue, R.cocycle.residue_mul]
  inv_mem' := by
    rintro g ⟨A, hgLinear, hgResidue⟩
    refine ⟨A⁻¹, ?_, ?_⟩
    · change
        g.linearIsometryEquiv⁻¹ = R.linear A⁻¹
      rw [hgLinear, map_inv]
    · have hgInvLinear :
          g⁻¹.linearIsometryEquiv = R.linear A⁻¹ := by
        change g.linearIsometryEquiv⁻¹ = R.linear A⁻¹
        rw [hgLinear, map_inv]
      have hactual :=
        R.translationResidue_mul g⁻¹ g A⁻¹ hgInvLinear
      have hidentityResidue :
          R.translationResidue 1 = 0 := by
        change standardTorusMk 2 (R.coordinates 0) = 0
        rw [map_zero, map_zero]
      have hactual' :
          R.translationResidue g⁻¹ +
              integralMatrixTorusMap
                (R.cocycle.matrix A⁻¹ :
                  Matrix (Fin 2) (Fin 2) ℤ)
                (R.translationResidue g) =
            0 := by
        simpa [hidentityResidue] using hactual.symm
      have hcocycle := R.cocycle.residue_mul A⁻¹ A
      have hcocycle' :
          0 =
            R.cocycle A⁻¹ +
              integralMatrixTorusMap
                (R.cocycle.matrix A⁻¹ :
                  Matrix (Fin 2) (Fin 2) ℤ)
                (R.cocycle A) := by
        simpa [R.cocycle.residue_one] using hcocycle
      apply add_right_cancel
        (b :=
          integralMatrixTorusMap
            (R.cocycle.matrix A⁻¹ :
              Matrix (Fin 2) (Fin 2) ℤ)
            (R.cocycle A))
      calc
        R.translationResidue g⁻¹ +
              integralMatrixTorusMap
                (R.cocycle.matrix A⁻¹ :
                  Matrix (Fin 2) (Fin 2) ℤ)
                (R.cocycle A) =
            0 := by simpa [hgResidue] using hactual'
        _ =
            R.cocycle A⁻¹ +
              integralMatrixTorusMap
                (R.cocycle.matrix A⁻¹ :
                  Matrix (Fin 2) (Fin 2) ℤ)
                (R.cocycle A) := hcocycle'

/-- Membership and a specified linear part determine the translation residue. -/
theorem translationResidue_eq_of_mem_of_linear
    (R : EuclideanCocycleRealization P)
    {g : EuclideanIsom 2} {A : P}
    (hg : g ∈ R.extensionSubgroup)
    (hlinear : g.linearIsometryEquiv = R.linear A) :
    R.translationResidue g = R.cocycle A := by
  rcases hg with ⟨B, hgLinear, hgResidue⟩
  have hBA : B = A := by
    apply R.linear_injective
    exact hgLinear.symm.trans hlinear
  simpa [hBA] using hgResidue

/-- Every basis translation belongs to the realized extension. -/
theorem basisTranslationGroup_le_extensionSubgroup
    (R : EuclideanCocycleRealization P) :
    basisTranslationGroup R.basis ≤ R.extensionSubgroup := by
  rintro _ ⟨v, rfl⟩
  refine ⟨1, ?_, ?_⟩
  · exact (map_one R.linear).symm
  · change R.translationResidue
        (translation (v.toAdd : E 2)) = R.cocycle 1
    change
      standardTorusMk 2
          (R.coordinates ((translation (v.toAdd : E 2)) 0)) =
        R.cocycle 1
    simp [translation]
    rw [R.cocycle.residue_one]
    change
      ((R.coordinates (v.toAdd : E 2) : E 2) :
          standardTorus 2) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    change
      R.coordinates (v.toAdd : E 2) ∈
        standardLattice 2
    exact
      (basisChange_mem_basisLattice_iff
        R.basis (standardBasis 2) (v.toAdd : E 2)).mp
        v.toAdd.property

/-- The realized extension contains two linearly independent translations. -/
theorem extensionSubgroup_cocompact
    (R : EuclideanCocycleRealization P) :
    ∃ v : Fin 2 → E 2, LinearIndependent ℝ v ∧
      ∀ i, ∃ g : EuclideanIsom 2,
        g ∈ R.extensionSubgroup ∧ IsTranslationBy g (v i) := by
  refine ⟨R.basis, R.basis.linearIndependent, ?_⟩
  intro i
  refine ⟨translation (R.basis i), ?_, ?_⟩
  · apply R.basisTranslationGroup_le_extensionSubgroup
    let v : basisLattice R.basis :=
      ⟨R.basis i, Submodule.subset_span ⟨i, rfl⟩⟩
    exact ⟨Multiplicative.ofAdd v, rfl⟩
  · intro x
    simp [translation_apply, add_comm]

/-- A finite Euclidean cocycle realization is properly discontinuous. -/
theorem extensionSubgroup_isDiscrete
    [Fintype P]
    (R : EuclideanCocycleRealization P) :
    IsDiscrete R.extensionSubgroup := by
  intro x ε hε
  let moving : Set (EuclideanIsom 2) :=
    {g | g ∈ R.extensionSubgroup ∧ dist (g x) x ≤ ε}
  let slice (A : P) : Set (EuclideanIsom 2) :=
    {g | g ∈ moving ∧ g.linearIsometryEquiv = R.linear A}
  have hslice : ∀ A : P, (slice A).Finite := by
    intro A
    by_cases hnonempty : (slice A).Nonempty
    · let gA : EuclideanIsom 2 := hnonempty.some
      have hgA : gA ∈ slice A := hnonempty.some_mem
      let f : EuclideanIsom 2 → E 2 :=
        fun g => g 0 - gA 0
      have hbounded :
          (Metric.closedBall (0 : E 2) (2 * ε) ∩
            basisLattice R.basis).Finite :=
        ZSpan.setFinite_inter R.basis Metric.isBounded_closedBall
      have himage :
          f '' slice A ⊆
            Metric.closedBall (0 : E 2) (2 * ε) ∩
              basisLattice R.basis := by
        rintro _ ⟨g, hg, rfl⟩
        have hgResidue :
            R.translationResidue g = R.cocycle A :=
          R.translationResidue_eq_of_mem_of_linear hg.1.1 hg.2
        have hgAResidue :
            R.translationResidue gA = R.cocycle A :=
          R.translationResidue_eq_of_mem_of_linear hgA.1.1 hgA.2
        have htorus :
            standardTorusMk 2
                (R.coordinates (g 0 - gA 0)) =
              0 := by
          rw [map_sub, map_sub]
          change
            R.translationResidue g -
                R.translationResidue gA =
              0
          rw [hgResidue, hgAResidue, sub_self]
        have hstandard :
            R.coordinates (g 0 - gA 0) ∈
              standardLattice 2 := by
          change
            ((R.coordinates (g 0 - gA 0) : E 2) :
                standardTorus 2) = 0 at htorus
          rw [QuotientAddGroup.eq_zero_iff] at htorus
          exact htorus
        have hlattice :
            g 0 - gA 0 ∈ basisLattice R.basis := by
          apply
            (basisChange_mem_basisLattice_iff
              R.basis (standardBasis 2) (g 0 - gA 0)).mpr
          exact hstandard
        have hgFormula :
            g x = g.linearIsometryEquiv x + g 0 := by
          simpa [add_comm] using g.map_vadd (0 : E 2) x
        have hgAFormula :
            gA x = gA.linearIsometryEquiv x + gA 0 := by
          simpa [add_comm] using gA.map_vadd (0 : E 2) x
        have hdifference :
            g x - gA x = g 0 - gA 0 := by
          rw [hgFormula, hgAFormula, hg.2, hgA.2]
          abel
        have hdistance :
            dist (g x) (gA x) ≤ 2 * ε := by
          calc
            dist (g x) (gA x) ≤
                dist (g x) x + dist x (gA x) :=
              dist_triangle _ _ _
            _ ≤ ε + ε := by
              gcongr
              · exact hg.1.2
              · simpa [dist_comm] using hgA.1.2
            _ = 2 * ε := by ring
        have hnorm :
            ‖g 0 - gA 0‖ ≤ 2 * ε := by
          simpa [dist_eq_norm, hdifference] using hdistance
        exact
          ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm,
            hlattice⟩
      have hinjective : Set.InjOn f (slice A) := by
        intro g hg h hh heq
        have hzero : g 0 = h 0 := by
          dsimp [f] at heq
          exact sub_left_injective heq
        apply AffineIsometryEquiv.ext
        intro y
        have hgFormula :
            g y = g.linearIsometryEquiv y + g 0 := by
          simpa [add_comm] using g.map_vadd (0 : E 2) y
        have hhFormula :
            h y = h.linearIsometryEquiv y + h 0 := by
          simpa [add_comm] using h.map_vadd (0 : E 2) y
        rw [hgFormula, hhFormula, hg.2, hh.2, hzero]
      exact
        (hbounded.subset himage).of_finite_image hinjective
    · rw [Set.not_nonempty_iff_eq_empty.mp hnonempty]
      exact Set.finite_empty
  have hcover : moving ⊆ ⋃ A : P, slice A := by
    intro g hg
    rcases hg.1 with ⟨A, hlinear, hresidue⟩
    exact Set.mem_iUnion.mpr ⟨A, hg, hlinear⟩
  exact (Set.finite_iUnion hslice).subset hcover

/-- The crystallographic group constructed from a finite Euclidean cocycle realization. -/
def crystallographicGroup
    [Fintype P]
    (R : EuclideanCocycleRealization P) :
    CrystallographicGroup 2 :=
  ⟨R.extensionSubgroup,
    {
      discrete := R.extensionSubgroup_isDiscrete
      cocompact := R.extensionSubgroup_cocompact
    }⟩

end EuclideanCocycleRealization

end

end Submission.Catalogue
