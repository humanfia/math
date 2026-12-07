import Submission.TranslationLattice

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

/-- The linear part of a Euclidean motion. -/
def linearPart {d : ℕ} (g : EuclideanIsom d) : E d ≃ₗ[ℝ] E d :=
  g.toAffineEquiv.linear

/-- The set of linear parts occurring in a subgroup of Euclidean motions. -/
def linearParts {d : ℕ} (G : Subgroup (EuclideanIsom d)) :
    Set (E d ≃ₗ[ℝ] E d) :=
  {A | ∃ g ∈ G, A = linearPart g}

/-- Left multiplication by a translation does not change the linear part. -/
@[simp]
theorem linearPart_translation_mul {d : ℕ} (v : E d) (g : EuclideanIsom d) :
    linearPart (translation v * g) = linearPart g := by
  change (LinearEquiv.refl ℝ (E d)) * g.toAffineEquiv.linear =
    g.toAffineEquiv.linear
  exact one_mul _

/-- Translate the image of zero into the fundamental domain spanned by `b`. -/
def normalizeAtLattice {d : ℕ} (b : Module.Basis (Fin d) ℝ (E d))
    (g : EuclideanIsom d) : EuclideanIsom d :=
  translation (-(ZSpan.floor b (g 0) : E d)) * g

@[simp]
theorem normalizeAtLattice_apply_zero {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (E d)) (g : EuclideanIsom d) :
    normalizeAtLattice b g 0 = ZSpan.fract b (g 0) := by
  simp [normalizeAtLattice, translation, ZSpan.fract_apply, sub_eq_add_neg,
    add_comm]

@[simp]
theorem linearPart_normalizeAtLattice {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (E d)) (g : EuclideanIsom d) :
    linearPart (normalizeAtLattice b g) = linearPart g := by
  simp [normalizeAtLattice]

theorem normalizeAtLattice_mem {d : ℕ}
    (G : Subgroup (EuclideanIsom d))
    (b : Module.Basis (Fin d) ℝ (E d))
    (hL : basisTranslationGroup b ≤ G)
    {g : EuclideanIsom d} (hg : g ∈ G) :
    normalizeAtLattice b g ∈ G := by
  apply G.mul_mem
  · apply hL
    let z : basisLattice b := ZSpan.floor b (g 0)
    exact ⟨Multiplicative.ofAdd (-z), rfl⟩
  · exact hg

/--
The point group is finite: normalize one representative for each linear part
into a bounded fundamental domain and apply proper discontinuity.
-/
theorem linearParts_finite {d : ℕ} (G : CrystallographicGroup d) :
    (linearParts G.1).Finite := by
  obtain ⟨b, hL⟩ := exists_basisTranslationGroup_le G
  let ε : ℝ := ∑ i, ‖b i‖ + 1
  have hε : 0 < ε := by
    have hsum : 0 ≤ ∑ i, ‖b i‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp [ε]
    linarith
  have hfinite :=
    G.2.discrete (0 : E d) ε hε
  refine (hfinite.image linearPart).subset ?_
  rintro A ⟨g, hg, rfl⟩
  refine ⟨normalizeAtLattice b g, ?_, ?_⟩
  · refine ⟨normalizeAtLattice_mem G.1 b hL hg, ?_⟩
    rw [normalizeAtLattice_apply_zero, dist_zero_right]
    exact (ZSpan.norm_fract_le b (g 0)).trans
      (le_add_of_nonneg_right zero_le_one)
  · exact linearPart_normalizeAtLattice b g

/-- The point-group representation on the intrinsic translation lattice. -/
def intrinsicPointGroupHom {d : ℕ} (G : CrystallographicGroup d) :
    G.1 →* (translationLattice G.1 ≃ₗ[ℤ] translationLattice G.1) where
  toFun g := linearPartOnTranslationLattice G.1 g.property
  map_one' := by
    apply LinearEquiv.ext
    intro v
    apply Subtype.ext
    rfl
  map_mul' g h := by
    apply LinearEquiv.ext
    intro v
    apply Subtype.ext
    rfl

/-- The finite integral point group attached to `G`. -/
abbrev intrinsicPointGroup {d : ℕ} (G : CrystallographicGroup d) :
    Subgroup (translationLattice G.1 ≃ₗ[ℤ] translationLattice G.1) :=
  (intrinsicPointGroupHom G).range

/-- Intrinsic lattice coordinates identify its automorphisms with `GL(d, ℤ)`. -/
noncomputable def latticeAutomorphismMatrixEquiv {d : ℕ}
    (G : CrystallographicGroup d) :
    (translationLattice G.1 ≃ₗ[ℤ] translationLattice G.1) ≃*
      Matrix.GeneralLinearGroup (Fin d) ℤ :=
  ((Matrix.GeneralLinearGroup.toLin' (translationLatticeZBasis G)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ
      (translationLattice G.1))).symm

/-- The point-group representation in integral matrix coordinates. -/
noncomputable def intrinsicMatrixPointGroupHom {d : ℕ}
    (G : CrystallographicGroup d) :
    G.1 →* Matrix.GeneralLinearGroup (Fin d) ℤ :=
  (latticeAutomorphismMatrixEquiv G).toMonoidHom.comp
    (intrinsicPointGroupHom G)

/-- The finite integral matrix point group attached to `G`. -/
noncomputable def intrinsicMatrixPointGroup {d : ℕ}
    (G : CrystallographicGroup d) :
    Subgroup (Matrix.GeneralLinearGroup (Fin d) ℤ) :=
  (intrinsicMatrixPointGroupHom G).range

/-- Choose an isometry realizing a linear part known to occur in `G`. -/
noncomputable def isometryOfLinearPart {d : ℕ}
    (G : CrystallographicGroup d) (A : linearParts G.1) :
    EuclideanIsom d :=
  A.property.choose

theorem isometryOfLinearPart_mem {d : ℕ}
    (G : CrystallographicGroup d) (A : linearParts G.1) :
    isometryOfLinearPart G A ∈ G.1 :=
  A.property.choose_spec.1

theorem linearPart_isometryOfLinearPart {d : ℕ}
    (G : CrystallographicGroup d) (A : linearParts G.1) :
    (A : E d ≃ₗ[ℝ] E d) = linearPart (isometryOfLinearPart G A) :=
  A.property.choose_spec.2

/-- Restrict an occurring real linear part to the intrinsic lattice. -/
noncomputable def latticeAutomorphismOfLinearPart {d : ℕ}
    (G : CrystallographicGroup d) (A : linearParts G.1) :
    translationLattice G.1 ≃ₗ[ℤ] translationLattice G.1 :=
  linearPartOnTranslationLattice G.1 (isometryOfLinearPart_mem G A)

theorem latticeAutomorphismOfLinearPart_eq {d : ℕ}
    (G : CrystallographicGroup d) (A : linearParts G.1)
    (g : EuclideanIsom d) (hg : g ∈ G.1)
    (hA : (A : E d ≃ₗ[ℝ] E d) = linearPart g) :
    latticeAutomorphismOfLinearPart G A =
      linearPartOnTranslationLattice G.1 hg := by
  apply LinearEquiv.ext
  intro v
  apply Subtype.ext
  exact DFunLike.congr_fun
    ((linearPart_isometryOfLinearPart G A).symm.trans hA) (v : E d)

/-- The integral point group remains finite after restriction to the lattice. -/
theorem intrinsicPointGroup_finite {d : ℕ}
    (G : CrystallographicGroup d) :
    (intrinsicPointGroup G : Set
      (translationLattice G.1 ≃ₗ[ℤ] translationLattice G.1)).Finite := by
  classical
  letI : Fintype (linearParts G.1) := (linearParts_finite G).fintype
  refine
    (Set.finite_univ.image (latticeAutomorphismOfLinearPart G)).subset ?_
  intro A hA
  rcases hA with ⟨g, rfl⟩
  let B : linearParts G.1 :=
    ⟨linearPart g.1, ⟨g.1, g.property, rfl⟩⟩
  refine ⟨B, Set.mem_univ B, ?_⟩
  exact latticeAutomorphismOfLinearPart_eq G B g.1 g.property rfl

/-- The matrix-coordinate point group is finite. -/
theorem intrinsicMatrixPointGroup_finite {d : ℕ}
    (G : CrystallographicGroup d) :
    (intrinsicMatrixPointGroup G : Set
      (Matrix.GeneralLinearGroup (Fin d) ℤ)).Finite := by
  refine
    ((intrinsicPointGroup_finite G).image
      (latticeAutomorphismMatrixEquiv G)).subset ?_
  intro A hA
  rcases hA with ⟨g, rfl⟩
  refine ⟨intrinsicPointGroupHom G g, ⟨g, rfl⟩, rfl⟩

/-- The point-group kernel consists exactly of translations belonging to `G`. -/
theorem mem_ker_intrinsicPointGroupHom_iff {d : ℕ}
    (G : CrystallographicGroup d) (g : G.1) :
    g ∈ (intrinsicPointGroupHom G).ker ↔
      ∃ v : translationLattice G.1,
        g.1 = translation (v : E d) := by
  constructor
  · intro hg
    have hrestriction :
        linearPartOnTranslationLattice G.1 g.property =
          linearPartOnTranslationLattice G.1 G.1.one_mem := by
      change intrinsicPointGroupHom G g =
        intrinsicPointGroupHom G (1 : G.1)
      rw [show intrinsicPointGroupHom G g = 1 from hg, map_one]
    have hlinear :
        g.1.toAffineEquiv.linear =
          (1 : EuclideanIsom d).toAffineEquiv.linear :=
      linearPart_eq_of_restriction_eq G g.property G.1.one_mem hrestriction
    have htranslation : g.1 = translation (g.1 0) := by
      apply AffineIsometryEquiv.ext
      intro x
      rw [translation_apply]
      calc
        g.1 x = g.1.toAffineEquiv.linear x + g.1 0 := by
          simpa using g.1.map_vadd (0 : E d) x
        _ = x + g.1 0 := by rw [hlinear]; rfl
        _ = g.1 0 + x := add_comm _ _
    have hv : g.1 0 ∈ translationLattice G.1 := by
      change translation (g.1 0) ∈ G.1
      rw [← htranslation]
      exact g.property
    exact ⟨⟨g.1 0, hv⟩, htranslation⟩
  · rintro ⟨v, hg⟩
    change intrinsicPointGroupHom G g = 1
    apply LinearEquiv.ext
    intro w
    apply Subtype.ext
    change g.1.toAffineEquiv.linear (w : E d) = (w : E d)
    rw [hg]
    rfl

/-- The subgroup of intrinsic translations, presented as the point-group kernel. -/
abbrev intrinsicTranslationSubgroup {d : ℕ}
    (G : CrystallographicGroup d) : Subgroup G.1 :=
  (intrinsicPointGroupHom G).ker

@[simp]
theorem mem_intrinsicTranslationSubgroup_iff {d : ℕ}
    (G : CrystallographicGroup d) (g : G.1) :
    g ∈ intrinsicTranslationSubgroup G ↔
      ∃ v : translationLattice G.1,
        g.1 = translation (v : E d) :=
  mem_ker_intrinsicPointGroupHom_iff G g

/-- The intrinsic translation subgroup has finite index. -/
theorem intrinsicTranslationSubgroup_finiteIndex {d : ℕ}
    (G : CrystallographicGroup d) :
    (intrinsicTranslationSubgroup G).FiniteIndex := by
  letI : Fintype (intrinsicPointGroup G) :=
    (intrinsicPointGroup_finite G).fintype
  change (intrinsicPointGroupHom G).ker.FiniteIndex
  infer_instance

/-- The quotient by translations is the integral point group. -/
noncomputable def quotientIntrinsicTranslationEquivPointGroup {d : ℕ}
    (G : CrystallographicGroup d) :
    G.1 ⧸ intrinsicTranslationSubgroup G ≃* intrinsicPointGroup G := by
  simpa only [intrinsicTranslationSubgroup, intrinsicPointGroup] using
    QuotientGroup.quotientKerEquivRange (intrinsicPointGroupHom G)

end

end Submission.Catalogue
