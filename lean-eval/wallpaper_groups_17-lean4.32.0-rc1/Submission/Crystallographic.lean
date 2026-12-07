import ChallengeDeps

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

/-- The standard coordinate basis of Euclidean `d`-space. -/
def standardBasis (d : ℕ) : Module.Basis (Fin d) ℝ (E d) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

/-- The integer span of the standard coordinate basis. -/
def standardLattice (d : ℕ) : Submodule ℤ (E d) :=
  Submodule.span ℤ (Set.range (standardBasis d))

/-- Translation by a vector, bundled as a Euclidean isometry. -/
def translation {d : ℕ} (v : E d) : EuclideanIsom d :=
  AffineIsometryEquiv.constVAdd ℝ (E d) v

@[simp]
theorem translation_apply {d : ℕ} (v x : E d) :
    translation v x = v + x := by
  rfl

/-- Integer-lattice translations form a homomorphism into the Euclidean group. -/
def latticeTranslationHom (d : ℕ) :
    Multiplicative (standardLattice d) →* EuclideanIsom d where
  toFun v := translation (v.toAdd : E d)
  map_one' := by
    ext x
    simp [translation]
  map_mul' v w := by
    ext x
    simp [translation, add_assoc]

/-- The group consisting only of translations by standard lattice vectors. -/
def standardTranslationGroup (d : ℕ) : Subgroup (EuclideanIsom d) :=
  (latticeTranslationHom d).range

theorem standardTranslationGroup_isDiscrete (d : ℕ) :
    IsDiscrete (standardTranslationGroup d) := by
  intro x ε _
  have hfinite :
      (Metric.closedBall (0 : E d) ε ∩ standardLattice d).Finite :=
    ZSpan.setFinite_inter (standardBasis d) Metric.isBounded_closedBall
  refine (hfinite.image (translation (d := d))).subset ?_
  intro g hg
  rcases hg.1 with ⟨v, rfl⟩
  refine ⟨(v.toAdd : E d), ?_, rfl⟩
  refine ⟨?_, v.toAdd.property⟩
  simpa [latticeTranslationHom, translation, dist_eq_norm] using hg.2

theorem standardTranslationGroup_isCrystallographic (d : ℕ) :
    IsCrystallographicGroup (standardTranslationGroup d) where
  discrete := standardTranslationGroup_isDiscrete d
  cocompact := by
    refine ⟨standardBasis d, (standardBasis d).linearIndependent, ?_⟩
    intro i
    let v : standardLattice d :=
      ⟨standardBasis d i, Submodule.subset_span ⟨i, rfl⟩⟩
    refine ⟨translation (standardBasis d i), ?_, ?_⟩
    · exact ⟨Multiplicative.ofAdd v, rfl⟩
    · intro x
      simp [translation, add_comm]

/-- The standard translation lattice as a crystallographic group. -/
def standardCrystallographicGroup (d : ℕ) : CrystallographicGroup d :=
  ⟨standardTranslationGroup d, standardTranslationGroup_isCrystallographic d⟩

/-- The integer lattice spanned by an arbitrary real basis. -/
def basisLattice {d : ℕ} (b : Module.Basis (Fin d) ℝ (E d)) :
    Submodule ℤ (E d) :=
  Submodule.span ℤ (Set.range b)

/-- Translation by vectors in the integer span of `b`. -/
def basisLatticeTranslationHom {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (E d)) :
    Multiplicative (basisLattice b) →* EuclideanIsom d where
  toFun v := translation (v.toAdd : E d)
  map_one' := by
    ext x
    simp [translation]
  map_mul' v w := by
    ext x
    simp [translation, add_assoc]

/-- The pure-translation group attached to an arbitrary real basis. -/
def basisTranslationGroup {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (E d)) : Subgroup (EuclideanIsom d) :=
  (basisLatticeTranslationHom b).range

theorem basisTranslationGroup_isDiscrete {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (E d)) :
    IsDiscrete (basisTranslationGroup b) := by
  intro x ε _
  have hfinite :
      (Metric.closedBall (0 : E d) ε ∩ basisLattice b).Finite :=
    ZSpan.setFinite_inter b Metric.isBounded_closedBall
  refine (hfinite.image (translation (d := d))).subset ?_
  intro g hg
  rcases hg.1 with ⟨v, rfl⟩
  refine ⟨(v.toAdd : E d), ?_, rfl⟩
  refine ⟨?_, v.toAdd.property⟩
  simpa [basisLatticeTranslationHom, translation, dist_eq_norm] using hg.2

theorem basisTranslationGroup_isCrystallographic {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (E d)) :
    IsCrystallographicGroup (basisTranslationGroup b) where
  discrete := basisTranslationGroup_isDiscrete b
  cocompact := by
    refine ⟨b, b.linearIndependent, ?_⟩
    intro i
    let v : basisLattice b :=
      ⟨b i, Submodule.subset_span ⟨i, rfl⟩⟩
    refine ⟨translation (b i), ?_, ?_⟩
    · exact ⟨Multiplicative.ofAdd v, rfl⟩
    · intro x
      simp [translation, add_comm]

/-- Every real basis determines a pure-translation crystallographic group. -/
def basisCrystallographicGroup {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (E d)) : CrystallographicGroup d :=
  ⟨basisTranslationGroup b, basisTranslationGroup_isCrystallographic b⟩

/-- The linear equivalence carrying one indexed basis to another. -/
noncomputable def basisChange {d : ℕ}
    (b c : Module.Basis (Fin d) ℝ (E d)) : E d ≃ₗ[ℝ] E d :=
  b.equiv c (Equiv.refl (Fin d))

@[simp]
theorem basisChange_basis {d : ℕ}
    (b c : Module.Basis (Fin d) ℝ (E d)) (i : Fin d) :
    basisChange b c (b i) = c i := by
  simp [basisChange]

theorem basisChange_mem_basisLattice {d : ℕ}
    (b c : Module.Basis (Fin d) ℝ (E d)) {v : E d}
    (hv : v ∈ basisLattice b) :
    basisChange b c v ∈ basisLattice c := by
  change v ∈ Submodule.span ℤ (Set.range b) at hv
  have hmap :
      basisChange b c v ∈
        Submodule.map
          ((basisChange b c).restrictScalars ℤ : E d →ₗ[ℤ] E d)
          (Submodule.span ℤ (Set.range b)) :=
    ⟨v, hv, by
      change basisChange b c v = basisChange b c v
      rfl⟩
  rw [ZSpan.map b (basisChange b c)] at hmap
  simpa [basisLattice, basisChange] using hmap

theorem linearEquiv_conjugates_translation {d : ℕ}
    (e : E d ≃ₗ[ℝ] E d) (v : E d) :
    e.toAffineEquiv *
          (translation v).toAffineEquiv *
          e.toAffineEquiv⁻¹ =
        (translation (e v)).toAffineEquiv := by
  ext x
  have hx : e (e.toAffineEquiv⁻¹ x) = x :=
    e.apply_symm_apply x
  simp [translation, hx, add_comm]

@[simp]
theorem basisChange_symm {d : ℕ}
    (b c : Module.Basis (Fin d) ℝ (E d)) :
    (basisChange b c).symm = basisChange c b := by
  simp [basisChange]

@[simp]
theorem basisChange_apply_basisChange {d : ℕ}
    (b c : Module.Basis (Fin d) ℝ (E d)) (v : E d) :
    basisChange b c (basisChange c b v) = v := by
  rw [← basisChange_symm b c]
  exact (basisChange b c).apply_symm_apply v

/--
Conjugation by a linear equivalence carrying one integer basis lattice onto
another carries the corresponding pure-translation groups onto one another.
-/
theorem linearEquiv_conjugates_basisTranslationGroup {d : ℕ}
    (b c : Module.Basis (Fin d) ℝ (E d)) (e : E d ≃ₗ[ℝ] E d)
    (hmem : ∀ v : E d, v ∈ basisLattice b ↔ e v ∈ basisLattice c) :
    {h : AffineGroup d |
        ∃ g ∈ basisTranslationGroup b,
          h = e.toAffineEquiv * g.toAffineEquiv * e.toAffineEquiv⁻¹} =
      {h : AffineGroup d |
        ∃ g ∈ basisTranslationGroup c, h = g.toAffineEquiv} := by
  ext h
  constructor
  · rintro ⟨g, ⟨v, rfl⟩, rfl⟩
    let w : basisLattice c :=
      ⟨e (v.toAdd : E d), (hmem (v.toAdd : E d)).mp v.toAdd.property⟩
    refine ⟨translation (w : E d), ⟨Multiplicative.ofAdd w, rfl⟩, ?_⟩
    simpa [basisLatticeTranslationHom, w] using
      linearEquiv_conjugates_translation e (v.toAdd : E d)
  · rintro ⟨g, ⟨w, rfl⟩, rfl⟩
    have hv : e.symm (w.toAdd : E d) ∈ basisLattice b := by
      apply (hmem (e.symm (w.toAdd : E d))).mpr
      simp
    let v : basisLattice b := ⟨e.symm (w.toAdd : E d), hv⟩
    refine ⟨translation (v : E d), ⟨Multiplicative.ofAdd v, rfl⟩, ?_⟩
    simpa [basisLatticeTranslationHom, v] using
      (linearEquiv_conjugates_translation e (v : E d)).symm

theorem basisChange_mem_basisLattice_iff {d : ℕ}
    (b c : Module.Basis (Fin d) ℝ (E d)) (v : E d) :
    v ∈ basisLattice b ↔ basisChange b c v ∈ basisLattice c := by
  constructor
  · exact basisChange_mem_basisLattice b c
  · intro hv
    have hback := basisChange_mem_basisLattice c b hv
    simpa using hback

/-- Pure-translation groups attached to any two real bases are affinely equivalent. -/
theorem basisTranslationGroup_affinelyEquivalent {d : ℕ}
    (b c : Module.Basis (Fin d) ℝ (E d)) :
    AffinelyEquivalent (basisTranslationGroup b) (basisTranslationGroup c) := by
  refine ⟨(basisChange b c).toAffineEquiv, ?_⟩
  exact linearEquiv_conjugates_basisTranslationGroup b c (basisChange b c)
    (basisChange_mem_basisLattice_iff b c)

theorem basisCrystallographicGroup_affinelyEquivalent {d : ℕ}
    (b c : Module.Basis (Fin d) ℝ (E d)) :
    AffinelyEquivalent (basisCrystallographicGroup b).1
      (basisCrystallographicGroup c).1 :=
  basisTranslationGroup_affinelyEquivalent b c

end

end Submission.Catalogue
