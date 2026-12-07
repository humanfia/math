import Submission.Structure

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

/-- Translation vectors whose translations belong to `G`. -/
def translationLattice {d : ℕ} (G : Subgroup (EuclideanIsom d)) :
    Submodule ℤ (E d) where
  carrier := {v | translation v ∈ G}
  zero_mem' := by
    change translation 0 ∈ G
    rw [translation_zero]
    exact G.one_mem
  add_mem' := by
    intro v w hv hw
    change translation (v + w) ∈ G
    rw [translation_add]
    exact G.mul_mem hv hw
  smul_mem' := by
    intro n v hv
    change translation (n • v) ∈ G
    rw [translation_zsmul]
    exact G.zpow_mem hv n

@[simp]
theorem mem_translationLattice {d : ℕ}
    (G : Subgroup (EuclideanIsom d)) (v : E d) :
    v ∈ translationLattice G ↔ translation v ∈ G :=
  Iff.rfl

theorem basisLattice_le_translationLattice {d : ℕ}
    (G : Subgroup (EuclideanIsom d))
    (b : Module.Basis (Fin d) ℝ (E d))
    (hL : basisTranslationGroup b ≤ G) :
    basisLattice b ≤ translationLattice G := by
  intro v hv
  apply hL
  exact
    ⟨Multiplicative.ofAdd (⟨v, hv⟩ : basisLattice b), rfl⟩

theorem exists_basisLattice_le_translationLattice {d : ℕ}
    (G : CrystallographicGroup d) :
    ∃ b : Module.Basis (Fin d) ℝ (E d),
      basisLattice b ≤ translationLattice G.1 := by
  obtain ⟨b, hL⟩ := exists_basisTranslationGroup_le G
  exact ⟨b, basisLattice_le_translationLattice G.1 b hL⟩

/--
Conjugating a translation by a Euclidean motion transports its vector by the
linear part of that motion.
-/
theorem isometry_conjugates_translation {d : ℕ}
    (g : EuclideanIsom d) (v : E d) :
    g * translation v * g⁻¹ =
      translation (g.toAffineEquiv.linear v) := by
  apply AffineIsometryEquiv.ext
  intro x
  change g (v + g⁻¹ x) = g.toAffineEquiv.linear v + x
  rw [show v + g⁻¹ x = v +ᵥ g⁻¹ x by rfl]
  rw [g.map_vadd]
  simp

/-- Every group element preserves the intrinsic translation lattice. -/
theorem linearPart_preserves_translationLattice {d : ℕ}
    (G : Subgroup (EuclideanIsom d))
    {g : EuclideanIsom d} (hg : g ∈ G) (v : E d) :
    v ∈ translationLattice G ↔
      g.toAffineEquiv.linear v ∈ translationLattice G := by
  constructor
  · intro hv
    change translation (g.toAffineEquiv.linear v) ∈ G
    rw [← isometry_conjugates_translation]
    exact G.mul_mem (G.mul_mem hg hv) (G.inv_mem hg)
  · intro hv
    have hmem :
        g⁻¹ * translation (g.toAffineEquiv.linear v) * (g⁻¹)⁻¹ ∈ G :=
      G.mul_mem (G.mul_mem (G.inv_mem hg) hv) (G.inv_mem (G.inv_mem hg))
    have heq :
        g⁻¹ * translation (g.toAffineEquiv.linear v) * (g⁻¹)⁻¹ =
          translation v := by
      rw [← isometry_conjugates_translation]
      group
    rw [heq] at hmem
    exact hmem

/--
The linear part of a group element maps the intrinsic translation lattice
onto itself.
-/
theorem linearPart_map_translationLattice {d : ℕ}
    (G : Subgroup (EuclideanIsom d))
    {g : EuclideanIsom d} (hg : g ∈ G) :
    Submodule.map
        (g.toAffineEquiv.linear.restrictScalars ℤ : E d →ₗ[ℤ] E d)
        (translationLattice G) =
      translationLattice G := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact (linearPart_preserves_translationLattice G hg v).mp hv
  · intro v hv
    refine ⟨g.toAffineEquiv.linear.symm v, ?_, ?_⟩
    · apply (linearPart_preserves_translationLattice G hg _).mpr
      simpa
    · simp

/--
The intrinsic translation lattice is discrete. This follows from proper
discontinuity at the origin because translation is injective.
-/
theorem translationLattice_discreteTopology {d : ℕ}
    (G : CrystallographicGroup d) :
    DiscreteTopology (translationLattice G.1) := by
  let L := translationLattice G.1
  let f : L → EuclideanIsom d := fun v => translation (v : E d)
  have hf : Function.Injective f := by
    intro v w hvw
    apply Subtype.ext
    have hzero :=
      congrArg (fun g : EuclideanIsom d => g (0 : E d)) hvw
    simpa [f, translation] using hzero
  have hclosedBall :
      (Metric.closedBall (0 : L) 1).Finite := by
    refine Set.Finite.of_finite_image (f := f) ?_ hf.injOn
    refine (G.2.discrete (0 : E d) 1 zero_lt_one).subset ?_
    rintro g ⟨v, hv, rfl⟩
    refine ⟨v.property, ?_⟩
    simpa [f, translation, Metric.mem_closedBall, dist_zero_right] using hv
  refine discreteTopology_of_isOpen_singleton_zero ?_
  refine isOpen_singleton_of_finite_mem_nhds 0
    (s := Metric.closedBall (0 : L) 1) ?_ hclosedBall
  exact Metric.closedBall_mem_nhds _ (by norm_num)

/-- The intrinsic translations span the whole ambient real vector space. -/
theorem translationLattice_span_top {d : ℕ}
    (G : CrystallographicGroup d) :
    Submodule.span ℝ (translationLattice G.1 : Set (E d)) = ⊤ := by
  obtain ⟨b, hb⟩ := exists_basisLattice_le_translationLattice G
  apply top_unique
  rw [← ZSpan.span_top b]
  exact Submodule.span_mono hb

/-- The intrinsic translation subgroup is a full `ℤ`-lattice. -/
theorem translationLattice_isZLattice {d : ℕ}
    (G : CrystallographicGroup d) :
    letI : DiscreteTopology (translationLattice G.1) :=
      translationLattice_discreteTopology G
    IsZLattice ℝ (translationLattice G.1) := by
  letI : DiscreteTopology (translationLattice G.1) :=
    translationLattice_discreteTopology G
  exact ⟨translationLattice_span_top G⟩

/-- A `ℤ`-basis of the intrinsic translation lattice, indexed by dimension. -/
noncomputable def translationLatticeZBasis {d : ℕ}
    (G : CrystallographicGroup d) :
    Module.Basis (Fin d) ℤ (translationLattice G.1) := by
  let L := translationLattice G.1
  letI : DiscreteTopology L := translationLattice_discreteTopology G
  letI : IsZLattice ℝ L := ⟨translationLattice_span_top G⟩
  exact
    (Module.Free.chooseBasis ℤ L).reindex
      (Fintype.equivOfCardEq (by
        rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ]
        simp))

/-- The chosen lattice basis, regarded as a real basis of Euclidean space. -/
noncomputable def translationLatticeBasis {d : ℕ}
    (G : CrystallographicGroup d) : Module.Basis (Fin d) ℝ (E d) := by
  letI : DiscreteTopology (translationLattice G.1) :=
    translationLattice_discreteTopology G
  letI : IsZLattice ℝ (translationLattice G.1) :=
    ⟨translationLattice_span_top G⟩
  exact
    (translationLatticeZBasis G).ofZLatticeBasis ℝ
      (translationLattice G.1)

/-- The chosen intrinsic basis generates exactly all translations in `G`. -/
theorem basisLattice_translationLatticeBasis {d : ℕ}
    (G : CrystallographicGroup d) :
    basisLattice (translationLatticeBasis G) = translationLattice G.1 := by
  letI : DiscreteTopology (translationLattice G.1) :=
    translationLattice_discreteTopology G
  letI : IsZLattice ℝ (translationLattice G.1) :=
    ⟨translationLattice_span_top G⟩
  exact (translationLatticeZBasis G).ofZLatticeBasis_span ℝ

/--
The linear part of a group element restricted to the intrinsic lattice as a
`ℤ`-linear automorphism.
-/
def linearPartOnTranslationLattice {d : ℕ}
    (G : Subgroup (EuclideanIsom d)) {g : EuclideanIsom d} (hg : g ∈ G) :
    translationLattice G ≃ₗ[ℤ] translationLattice G :=
  (g.toAffineEquiv.linear.restrictScalars ℤ).ofSubmodules
    (translationLattice G) (translationLattice G)
    (linearPart_map_translationLattice G hg)

@[simp]
theorem coe_linearPartOnTranslationLattice {d : ℕ}
    (G : Subgroup (EuclideanIsom d)) {g : EuclideanIsom d} (hg : g ∈ G)
    (v : translationLattice G) :
    ((linearPartOnTranslationLattice G hg v :
        translationLattice G) : E d) =
      g.toAffineEquiv.linear (v : E d) :=
  rfl

/-- Every group element preserves the integer span of the intrinsic basis. -/
theorem linearPart_mem_basisLattice_translationLatticeBasis_iff {d : ℕ}
    (G : CrystallographicGroup d) {g : EuclideanIsom d} (hg : g ∈ G.1)
    (v : E d) :
    v ∈ basisLattice (translationLatticeBasis G) ↔
      g.toAffineEquiv.linear v ∈
        basisLattice (translationLatticeBasis G) := by
  rw [basisLattice_translationLatticeBasis G]
  exact linearPart_preserves_translationLattice G.1 hg v

/--
Two linear parts agreeing on the intrinsic full-rank lattice agree on the
whole ambient space.
-/
theorem linearPart_eq_of_restriction_eq {d : ℕ}
    (G : CrystallographicGroup d) {g h : EuclideanIsom d}
    (hg : g ∈ G.1) (hh : h ∈ G.1)
    (heq :
      linearPartOnTranslationLattice G.1 hg =
        linearPartOnTranslationLattice G.1 hh) :
    g.toAffineEquiv.linear = h.toAffineEquiv.linear := by
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext_on (translationLattice_span_top G)
  intro v hv
  have hrestricted :=
    DFunLike.congr_fun heq
      (⟨v, hv⟩ : translationLattice G.1)
  exact congrArg Subtype.val hrestricted

end

end Submission.Catalogue
