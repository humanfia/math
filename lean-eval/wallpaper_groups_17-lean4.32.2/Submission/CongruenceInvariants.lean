import Submission.RepresentativeNumericalInvariants
import Submission.Equivalence

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

/--
An orientation-reversing point-group element acts trivially on the intrinsic
translation lattice modulo two.
-/
def HasModTwoTrivialOrientationReverser
    {d : ℕ} (G : Subgroup (EuclideanIsom d)) : Prop :=
  ∃ A : linearParts G,
    LinearEquiv.det A.1 = -1 ∧
      ∀ v : E d, v ∈ translationLattice G →
        ∃ w : E d, w ∈ translationLattice G ∧
          A.1 v - v = (2 : ℤ) • w

/--
There is a nonzero class modulo three in the translation lattice fixed by
every orientation-reversing point-group element.
-/
def HasCommonReflectionClassModThree
    {d : ℕ} (G : Subgroup (EuclideanIsom d)) : Prop :=
  ∃ v : E d,
    v ∈ translationLattice G ∧
      (¬ ∃ w : E d, w ∈ translationLattice G ∧
        v = (3 : ℤ) • w) ∧
      ∀ A : linearParts G, LinearEquiv.det A.1 = -1 →
        ∃ w : E d, w ∈ translationLattice G ∧
          A.1 v - v = (3 : ℤ) • w

private theorem hasModTwoTrivialOrientationReverser_of_affinelyEquivalent
    {d : ℕ} {G H : Subgroup (EuclideanIsom d)}
    (h : AffinelyEquivalent G H)
    (hG : HasModTwoTrivialOrientationReverser G) :
    HasModTwoTrivialOrientationReverser H := by
  rcases h with ⟨φ, hφ⟩
  rcases hG with ⟨A, hdet, haction⟩
  let e := affineConjugacyLinearPartsEquiv φ hφ
  refine ⟨e A, ?_, ?_⟩
  · change LinearEquiv.det (φ.linear * A.1 * φ.linear⁻¹) = -1
    simpa [map_mul, map_inv] using hdet
  · intro v hv
    let u : E d := φ.linear.symm v
    have hu : u ∈ translationLattice G := by
      apply (affineConjugacy_translationLattice_iff hφ u).mpr
      simpa [u] using hv
    rcases haction u hu with ⟨w, hw, hAw⟩
    refine ⟨φ.linear w,
      (affineConjugacy_translationLattice_iff hφ w).mp hw, ?_⟩
    have hvEq : φ.linear u = v := by simp [u]
    rw [← hvEq]
    change
      (φ.linear * A.1 * φ.linear⁻¹) (φ.linear u) -
          φ.linear u =
        (2 : ℤ) • φ.linear w
    simpa using congrArg φ.linear hAw

theorem AffinelyEquivalent.hasModTwoTrivialOrientationReverser_iff
    {d : ℕ} {G H : Subgroup (EuclideanIsom d)}
    (h : AffinelyEquivalent G H) :
    HasModTwoTrivialOrientationReverser G ↔
      HasModTwoTrivialOrientationReverser H :=
  ⟨hasModTwoTrivialOrientationReverser_of_affinelyEquivalent h,
    hasModTwoTrivialOrientationReverser_of_affinelyEquivalent
      (Submission.Helpers.affinelyEquivalent_symm h)⟩

private theorem hasCommonReflectionClassModThree_of_affinelyEquivalent
    {d : ℕ} {G H : Subgroup (EuclideanIsom d)}
    (h : AffinelyEquivalent G H)
    (hG : HasCommonReflectionClassModThree G) :
    HasCommonReflectionClassModThree H := by
  rcases h with ⟨φ, hφ⟩
  rcases hG with ⟨v, hv, hprimitive, hfixed⟩
  let e := affineConjugacyLinearPartsEquiv φ hφ
  refine
    ⟨φ.linear v,
      (affineConjugacy_translationLattice_iff hφ v).mp hv, ?_, ?_⟩
  · rintro ⟨w, hw, hvw⟩
    let u : E d := φ.linear.symm w
    have hu : u ∈ translationLattice G := by
      apply (affineConjugacy_translationLattice_iff hφ u).mpr
      simpa [u] using hw
    apply hprimitive
    refine ⟨u, hu, ?_⟩
    apply φ.linear.injective
    simpa [u] using hvw
  · intro B hBdet
    let A : linearParts G := e.symm B
    have hAdet : LinearEquiv.det A.1 = -1 := by
      have hBval :
          B.1 = φ.linear * A.1 * φ.linear⁻¹ := by
        change B.1 = (e A).1
        exact congrArg Subtype.val (e.apply_symm_apply B).symm
      rw [hBval] at hBdet
      simpa [map_mul, map_inv] using hBdet
    rcases hfixed A hAdet with ⟨w, hw, hAw⟩
    refine ⟨φ.linear w,
      (affineConjugacy_translationLattice_iff hφ w).mp hw, ?_⟩
    have hBval :
        B.1 = φ.linear * A.1 * φ.linear⁻¹ := by
      change B.1 = (e A).1
      exact congrArg Subtype.val (e.apply_symm_apply B).symm
    rw [hBval]
    change
      (φ.linear * A.1 * φ.linear⁻¹) (φ.linear v) -
          φ.linear v =
        (3 : ℤ) • φ.linear w
    simpa using congrArg φ.linear hAw

theorem AffinelyEquivalent.hasCommonReflectionClassModThree_iff
    {d : ℕ} {G H : Subgroup (EuclideanIsom d)}
    (h : AffinelyEquivalent G H) :
    HasCommonReflectionClassModThree G ↔
      HasCommonReflectionClassModThree H :=
  ⟨hasCommonReflectionClassModThree_of_affinelyEquivalent h,
    hasCommonReflectionClassModThree_of_affinelyEquivalent
      (Submission.Helpers.affinelyEquivalent_symm h)⟩

end

end Submission.Catalogue
