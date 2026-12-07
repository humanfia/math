import Submission.ProjectiveMorphismsSerre
import Mathlib.AlgebraicGeometry.Limits

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits

namespace Submission.Chow

noncomputable section

variable {X Y : Scheme.{0}} (g : X ⟶ Y)

/-- The data required from a Chow envelope in the later support dévissage. -/
structure Envelope where
  source : Scheme.{0}
  modification : source ⟶ X
  isProper : IsProper modification
  isSurjective : Surjective modification
  denseOpen : X.Opens
  dense_denseOpen : Dense (denseOpen : Set X)
  denseIso : (modification ⁻¹ᵁ denseOpen : Scheme) ≅ denseOpen
  denseIso_hom : denseIso.hom = modification ∣_ denseOpen
  sourceFactorization :
    Submission.ProjectiveMorphisms.Factorization (modification ≫ g)

attribute [instance] Envelope.isProper
attribute [instance] Envelope.isSurjective

/-- A dense open together with the projective-factorization data produced by
the quasi-projective-open step of Chow's lemma. -/
structure DenseQuasiProjective where
  open_ : X.Opens
  dense_open : Dense (open_ : Set X)
  target : Scheme.{0}
  projection : target ⟶ Y
  projectionProper : IsProper projection
  projectionFactorization :
    Submission.ProjectiveMorphisms.Factorization projection
  immersion : (open_ : Scheme) ⟶ target
  immersionImmersion : IsImmersion immersion
  comm : open_.ι ≫ g = immersion ≫ projection

attribute [instance] DenseQuasiProjective.projectionProper
attribute [instance] DenseQuasiProjective.immersionImmersion

/-- The graph of compatible morphisms into a scheme-theoretic fiber product. -/
noncomputable def graph {U P : Scheme.{0}} (u : U ⟶ X) (j : U ⟶ P)
    (p : P ⟶ Y) (comm : u ≫ g = j ≫ p) :
    U ⟶ pullback g p :=
  pullback.lift u j comm

@[reassoc]
lemma graph_fst {U P : Scheme.{0}} (u : U ⟶ X) (j : U ⟶ P)
    (p : P ⟶ Y) (comm : u ≫ g = j ≫ p) :
    graph g u j p comm ≫ pullback.fst g p = u :=
  pullback.lift_fst _ _ _

@[reassoc]
lemma graph_snd {U P : Scheme.{0}} (u : U ⟶ X) (j : U ⟶ P)
    (p : P ⟶ Y) (comm : u ≫ g = j ≫ p) :
    graph g u j p comm ≫ pullback.snd g p = j :=
  pullback.lift_snd _ _ _

namespace DenseQuasiProjective

variable (D : DenseQuasiProjective g)

/-- The graph of the dense quasi-projective open in the projective target. -/
noncomputable def graphMap :
    (D.open_ : Scheme) ⟶ CategoryTheory.Limits.pullback g D.projection :=
  graph g D.open_.ι D.immersion D.projection D.comm

instance graphMap_isImmersion :
    IsImmersion D.graphMap := by
  let q := CategoryTheory.Limits.pullback.fst g D.projection
  haveI : IsImmersion (D.graphMap ≫ q) := by
    change IsImmersion
      (graph g D.open_.ι D.immersion D.projection D.comm ≫ q)
    rw [graph_fst]
    infer_instance
  exact IsImmersion.of_comp D.graphMap q

/-- The scheme-theoretic closure of the graph. -/
noncomputable abbrev graphClosure : Scheme.{0} :=
  D.graphMap.image

/-- The closed immersion of the graph closure into the ambient fiber product. -/
noncomputable abbrev graphClosureι :
    D.graphClosure ⟶ CategoryTheory.Limits.pullback g D.projection :=
  D.graphMap.imageι

instance graphClosureι_isClosedImmersion :
    IsClosedImmersion D.graphClosureι := inferInstance

/-- Projection of the graph closure to the original scheme. -/
noncomputable def graphClosureModification :
  D.graphClosure ⟶ X :=
  D.graphClosureι ≫ CategoryTheory.Limits.pullback.fst g D.projection

instance graphClosureModification_isProper :
    IsProper D.graphClosureModification := by
  dsimp [graphClosureModification]
  infer_instance

instance graphMap_quasiCompact [IsNoetherian X] :
    QuasiCompact D.graphMap := by
  letI : NoetherianSpace X :=
    IsNoetherian.noetherianSpace
  letI : NoetherianSpace (D.open_ : Set X) :=
    TopologicalSpace.NoetherianSpace.set (D.open_ : Set X)
  constructor
  intro U hU hUcompact
  change IsCompact
    {x : (D.open_ : Set X) | (graphMap g D) x ∈ U}
  exact TopologicalSpace.NoetherianSpace.isCompact _

instance graphToClosure_isDominant [IsNoetherian X] :
    IsDominant D.graphMap.toImage := inferInstance

instance graphToClosure_isOpenImmersion [IsNoetherian X] :
    IsOpenImmersion D.graphMap.toImage := inferInstance

@[reassoc]
lemma graphToClosure_fac :
    D.graphMap.toImage ≫ D.graphClosureModification = D.open_.ι := by
  rw [graphClosureModification, Scheme.Hom.toImage_imageι_assoc]
  exact graph_fst g D.open_.ι D.immersion D.projection D.comm

@[reassoc]
lemma graphClosureι_snd :
    D.graphClosureι ≫ CategoryTheory.Limits.pullback.snd g D.projection ≫
        D.projection =
      D.graphClosureModification ≫ g := by
  rw [graphClosureModification, Category.assoc,
    CategoryTheory.Limits.pullback.condition]

variable [IsNoetherian X]

noncomputable abbrev graphAmbientOpen :
    (CategoryTheory.Limits.pullback g D.projection).Opens :=
  CategoryTheory.Limits.pullback.fst g D.projection ⁻¹ᵁ D.open_

noncomputable def graphLift :
    (D.open_ : Scheme) ⟶ (D.graphAmbientOpen : Scheme) := by
  apply IsOpenImmersion.lift D.graphAmbientOpen.ι D.graphMap
  intro x hx
  obtain ⟨u, rfl⟩ := hx
  refine ⟨⟨D.graphMap.base u, ?_⟩, rfl⟩
  change CategoryTheory.Limits.pullback.fst g D.projection
    (D.graphMap.base u) ∈ D.open_
  have h :
      D.graphMap ≫ CategoryTheory.Limits.pullback.fst g D.projection =
        D.open_.ι :=
    graph_fst g D.open_.ι D.immersion D.projection D.comm
  rw [← Scheme.Hom.comp_apply, h]
  exact u.2

omit [AlgebraicGeometry.IsNoetherian X] in
@[reassoc (attr := simp)]
lemma graphLift_ι :
    D.graphLift ≫ D.graphAmbientOpen.ι = D.graphMap :=
  IsOpenImmersion.lift_fac _ _ _

noncomputable abbrev graphAmbientProjection :
    (D.graphAmbientOpen : Scheme) ⟶ (D.open_ : Scheme) :=
  CategoryTheory.Limits.pullback.fst g D.projection ∣_ D.open_

omit [AlgebraicGeometry.IsNoetherian X] in
lemma graphLift_projection :
    D.graphLift ≫ D.graphAmbientProjection = 𝟙 _ := by
  rw [← cancel_mono D.open_.ι, Category.assoc, morphismRestrict_ι,
    Category.id_comp, graphLift_ι_assoc]
  exact graph_fst g D.open_.ι D.immersion D.projection D.comm

instance graphAmbientProjection_isSeparated :
    IsSeparated D.graphAmbientProjection := by
  infer_instance

instance graphLift_isClosedImmersion :
    IsClosedImmersion D.graphLift := by
  haveI : IsClosedImmersion (D.graphLift ≫ D.graphAmbientProjection) := by
    rw [graphLift_projection]
    infer_instance
  exact IsClosedImmersion.of_comp D.graphLift D.graphAmbientProjection

omit [AlgebraicGeometry.IsNoetherian X] in
lemma preimage_range_graphMap :
    D.graphAmbientOpen.ι.base ⁻¹' Set.range D.graphMap =
      Set.range D.graphLift := by
  ext z
  constructor
  · rintro ⟨u, hu⟩
    use u
    apply D.graphAmbientOpen.ι.isEmbedding.injective
    simpa only [← Scheme.Hom.comp_apply, graphLift_ι] using hu
  · rintro ⟨u, rfl⟩
    exact ⟨u, by simp only [← Scheme.Hom.comp_apply, graphLift_ι]⟩

omit [AlgebraicGeometry.IsNoetherian X] in
lemma graphAmbientOpen_le_coborder :
    (D.graphAmbientOpen : Set _) ⊆ coborder (Set.range D.graphMap) := by
  have hclosed : IsClosed (Set.range D.graphLift) :=
    D.graphLift.isClosedEmbedding.isClosed_range
  have hcoborder :
      coborder (D.graphAmbientOpen.ι.base ⁻¹' Set.range D.graphMap) = Set.univ := by
    rw [D.preimage_range_graphMap]
    exact hclosed.coborder_eq
  rw [D.graphAmbientOpen.ι.isOpenEmbedding.coborder_preimage] at hcoborder
  intro z hz
  let w : D.graphAmbientOpen := ⟨z, hz⟩
  exact hcoborder.ge (Set.mem_univ w)

lemma preimage_open_range_graphToClosure :
    D.graphClosureModification ⁻¹ᵁ D.open_ =
      D.graphMap.toImage.opensRange := by
  ext z
  constructor
  · intro hz
    have hzClosure :
        D.graphClosureι.base z ∈ closure (Set.range D.graphMap.base) := by
      rw [← Scheme.Hom.support_ker, ← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨z, rfl⟩
    have hzOpen : D.graphClosureι.base z ∈ D.graphAmbientOpen := by
      change CategoryTheory.Limits.pullback.fst g D.projection
        (D.graphClosureι.base z) ∈ D.open_
      change D.graphClosureModification.base z ∈ D.open_ at hz
      exact hz
    have hzGraph :
        D.graphClosureι.base z ∈ Set.range D.graphMap.base := by
      rw [← closure_inter_coborder (s := Set.range D.graphMap.base)]
      exact ⟨hzClosure,
        (graphAmbientOpen_le_coborder (g := g) D) hzOpen⟩
    obtain ⟨u, hu⟩ := hzGraph
    refine ⟨u, ?_⟩
    apply D.graphClosureι.isEmbedding.injective
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι]
    exact hu
  · rintro ⟨u, rfl⟩
    change D.graphClosureModification.base (D.graphMap.toImage.base u) ∈ D.open_
    rw [← Scheme.Hom.comp_apply, graphToClosure_fac]
    exact u.2

theorem graphToClosure_isPullback :
    IsPullback (𝟙 (D.open_ : Scheme)) D.graphMap.toImage
      D.open_.ι D.graphClosureModification := by
  apply IsOpenImmersion.isPullback
  · simpa using D.graphToClosure_fac
  · simpa [Scheme.Opens.opensRange_ι] using
      D.preimage_open_range_graphToClosure

noncomputable def graphDenseIso :
    (D.graphClosureModification ⁻¹ᵁ D.open_ : Scheme) ≅
      (D.open_ : Scheme) :=
  (D.graphToClosure_isPullback.isoPullback ≪≫
    pullbackSymmetry D.open_.ι D.graphClosureModification ≪≫
    pullbackRestrictIsoRestrict D.graphClosureModification D.open_).symm

lemma graphDenseIso_hom :
    D.graphDenseIso.hom =
      D.graphClosureModification ∣_ D.open_ := by
  rw [← cancel_mono D.open_.ι, morphismRestrict_ι]
  change
    (pullbackRestrictIsoRestrict D.graphClosureModification D.open_).inv ≫
        (pullbackSymmetry D.open_.ι D.graphClosureModification).inv ≫
        D.graphToClosure_isPullback.isoPullback.inv ≫ D.open_.ι =
      (D.graphClosureModification ⁻¹ᵁ D.open_).ι ≫
        D.graphClosureModification
  have hH :
      D.graphToClosure_isPullback.isoPullback.inv =
        pullback.fst D.open_.ι D.graphClosureModification := by
    simpa using D.graphToClosure_isPullback.isoPullback_inv_fst
  rw [hH]
  simp only [pullbackSymmetry_inv_comp_fst_assoc]
  have hpb :
      pullback.snd D.graphClosureModification D.open_.ι ≫ D.open_.ι =
        pullback.fst D.graphClosureModification D.open_.ι ≫
          D.graphClosureModification :=
    pullback.condition.symm
  rw [hpb, pullbackRestrictIsoRestrict_inv_fst_assoc]

noncomputable def envelope
    (isSurjective : Surjective D.graphClosureModification)
    (sourceFactorization :
      Submission.ProjectiveMorphisms.Factorization
        (D.graphClosureModification ≫ g))
    : Envelope g where
  source := D.graphClosure
  modification := D.graphClosureModification
  isProper := inferInstance
  isSurjective := isSurjective
  denseOpen := D.open_
  dense_denseOpen := D.dense_open
  denseIso := D.graphDenseIso
  denseIso_hom := D.graphDenseIso_hom
  sourceFactorization := sourceFactorization

end DenseQuasiProjective

section Integral

variable [IsIntegral X]

/-- An affine neighborhood of the generic point of an integral scheme. -/
noncomputable def denseAffineOpen : X.affineOpens :=
  by
    classical
    exact if h : IsAffine X then
      letI : IsAffine X := h
      ⟨⊤, isAffineOpen_top X⟩
    else
      ⟨Classical.choose
          (exists_isAffineOpen_mem_and_subset
            (X := X) (U := ⊤)
            (show genericPoint X ∈ (⊤ : X.Opens) from trivial)),
        (Classical.choose_spec
          (exists_isAffineOpen_mem_and_subset
            (X := X) (U := ⊤)
            (show genericPoint X ∈ (⊤ : X.Opens) from trivial))).1⟩

lemma denseAffineOpen_eq_top [IsAffine X] :
    (denseAffineOpen (X := X) : X.Opens) = ⊤ := by
  classical
  rw [denseAffineOpen, dif_pos (inferInstance : IsAffine X)]

lemma genericPoint_mem_denseAffineOpen :
    genericPoint X ∈ (denseAffineOpen (X := X) : X.Opens) :=
  by
    by_cases h : IsAffine X
    · letI : IsAffine X := h
      rw [denseAffineOpen_eq_top]
      trivial
    · classical
      rw [denseAffineOpen, dif_neg h]
      exact
        (Classical.choose_spec
          (exists_isAffineOpen_mem_and_subset
            (X := X) (U := ⊤)
            (show genericPoint X ∈ (⊤ : X.Opens) from trivial))).2.1

lemma dense_denseAffineOpen :
    Dense ((denseAffineOpen (X := X) : X.Opens) : Set X) := by
  rw [dense_iff_closure_eq]
  apply le_antisymm (closure_minimal (by simp) isClosed_univ)
  rw [← genericPoint_closure X]
  exact closure_mono
    (Set.singleton_subset_iff.mpr genericPoint_mem_denseAffineOpen)

variable (g : X ⟶ Spec (CommRingCat.of ℚ)) [LocallyOfFiniteType g]

/-- The coordinate-ring map of the dense affine chart over `ℚ`. -/
noncomputable def denseAffineAlgebraMap :
    ℚ →+* Γ(X, (denseAffineOpen (X := X) : X.Opens)) :=
  (g.appLE (⊤ : (Spec (CommRingCat.of ℚ)).Opens)
      (denseAffineOpen (X := X) : X.Opens) (by simp)).hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv.hom

lemma denseAffineAlgebraMap_finiteType :
    (denseAffineAlgebraMap g).FiniteType := by
  apply RingHom.FiniteType.comp
  · exact g.finiteType_appLE
      (isAffineOpen_top (Spec (CommRingCat.of ℚ)))
      (denseAffineOpen (X := X)).2 (by simp)
  · exact RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv).2

@[reducible]
noncomputable def denseAffineAlgebra :
    Algebra ℚ Γ(X, (denseAffineOpen (X := X) : X.Opens)) :=
  (denseAffineAlgebraMap g).toAlgebra

/-- A finite polynomial presentation of the dense affine chart. -/
noncomputable def denseAffinePresentation :
    letI := denseAffineAlgebra g
    Σ n : ℕ,
      { f : MvPolynomial (Fin n) ℚ →ₐ[ℚ]
          Γ(X, (denseAffineOpen (X := X) : X.Opens)) //
        Function.Surjective f } := by
  letI := denseAffineAlgebra g
  letI : Algebra.FiniteType ℚ
      Γ(X, (denseAffineOpen (X := X) : X.Opens)) :=
    denseAffineAlgebraMap_finiteType g
  let h := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType ℚ
      Γ(X, (denseAffineOpen (X := X) : X.Opens)))
  exact ⟨Classical.choose h,
    ⟨Classical.choose (Classical.choose_spec h),
      Classical.choose_spec (Classical.choose_spec h)⟩⟩

/-- The dimension of an affine space containing the dense affine chart. -/
noncomputable abbrev denseAffineDimension : ℕ :=
  (denseAffinePresentation g).1

/-- The chosen polynomial presentation map. -/
noncomputable abbrev denseAffinePresentationMap :
    letI := denseAffineAlgebra g
    MvPolynomial (Fin (denseAffineDimension g)) ℚ →ₐ[ℚ]
      Γ(X, (denseAffineOpen (X := X) : X.Opens)) :=
  (denseAffinePresentation g).2.1

lemma denseAffinePresentationMap_surjective :
    Function.Surjective (denseAffinePresentationMap g) :=
  (denseAffinePresentation g).2.2

/-- The dense affine chart as a closed subscheme of affine space. -/
noncomputable def denseAffineToAffineSpace :
    (denseAffineOpen (X := X) : Scheme) ⟶
      Spec (CommRingCat.of
        (MvPolynomial (Fin (denseAffineDimension g)) ℚ)) := by
  letI := denseAffineAlgebra g
  exact (denseAffineOpen (X := X)).2.isoSpec.hom ≫
    Spec.map (CommRingCat.ofHom
      (denseAffinePresentationMap g).toRingHom)

instance denseAffineToAffineSpace_isClosedImmersion :
    IsClosedImmersion (denseAffineToAffineSpace g) := by
  letI := denseAffineAlgebra g
  let q := Spec.map (CommRingCat.ofHom
    (denseAffinePresentationMap g).toRingHom)
  haveI : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective _
      (denseAffinePresentationMap_surjective g)
  change IsClosedImmersion
    ((denseAffineOpen (X := X)).2.isoSpec.hom ≫ q)
  infer_instance

end Integral

end

end Submission.Chow
