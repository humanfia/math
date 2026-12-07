import Submission.ChowProjective
import Submission.ProjectiveFiniteProductFactorization
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Submission.Chow

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

private abbrev properOver (S : Scheme.{0}) :
    CategoryTheory.ObjectProperty (Over S) :=
  fun A => IsProper A.hom

private lemma properOver_of_iso (S : Scheme.{0}) {A B : Over S}
    (e : A ≅ B) (hA : IsProper A.hom) :
    IsProper B.hom := by
  haveI : IsIso e.inv.left := inferInstance
  have h : IsProper (e.inv.left ≫ A.hom) :=
    (MorphismProperty.cancel_left_of_respectsIso
      (@IsProper) e.inv.left A.hom).2 hA
  rw [e.inv.w] at h
  exact h

private instance (S : Scheme.{0}) :
    (properOver S).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨h⟩
    let A := h.diag.obj ⟨Limits.WalkingPair.left⟩
    let B := h.diag.obj ⟨Limits.WalkingPair.right⟩
    let cone : Limits.Cone h.diag := { pt := X, π := h.π }
    let c :=
      (Limits.Cone.postcompose (Limits.diagramIsoPair h.diag).hom).obj cone
    let hc : Limits.IsLimit c :=
      (Limits.IsLimit.postcomposeHomEquiv
        (Limits.diagramIsoPair h.diag) cone).symm h.isLimit
    letI : IsProper A.hom :=
      h.prop_diag_obj ⟨Limits.WalkingPair.left⟩
    letI : IsProper B.hom :=
      h.prop_diag_obj ⟨Limits.WalkingPair.right⟩
    letI : IsProper (A ⨯ B).hom := by
      haveI : IsProper (Limits.prod.fst : A ⨯ B ⟶ A).left := by
        rw [← Over.prodLeftIsoPullback_hom_fst A B]
        infer_instance
      rw [← (Limits.prod.fst : A ⨯ B ⟶ A).w]
      infer_instance
    have hp : IsProper (Limits.limit (Limits.pair A B)).hom := by
      change IsProper (A ⨯ B).hom
      infer_instance
    have hp' :
        IsProper (Limits.limit.cone (Limits.pair A B)).pt.hom := by
      change IsProper (Limits.limit (Limits.pair A B)).hom
      exact hp
    exact properOver_of_iso S
      (hc.conePointUniqueUpToIso
        (Limits.limit.isLimit (Limits.pair A B))).symm hp'

private instance (S : Scheme.{0}) :
    (properOver S).IsClosedUnderLimitsOfShape
      (Discrete PEmpty.{1}) where
  limitsOfShape_le := by
    rintro X ⟨h⟩
    let cone : Limits.Cone h.diag := { pt := X, π := h.π }
    let hX : Limits.IsTerminal X :=
      (Limits.isLimitEquivIsTerminalOfIsEmpty (Over S) cone) h.isLimit
    let e : (⊤_ (Over S)) ≅ X :=
      Limits.terminalIsTerminal.uniqueUpToIso hX
    let e₀ := Limits.terminalIsTerminal.uniqueUpToIso
      (Over.mkIdTerminal (X := S))
    haveI : IsIso e₀.hom.left := inferInstance
    have hterminal : IsProper (⊤_ (Over S)).hom := by
      rw [← e₀.hom.w]
      have hid : IsProper (Over.mk (𝟙 S)).hom := by
        change IsProper (𝟙 S)
        infer_instance
      exact
        (MorphismProperty.cancel_left_of_respectsIso
          (@IsProper) e₀.hom.left (Over.mk (𝟙 S)).hom).2 hid
    exact properOver_of_iso S e hterminal

private instance (S : Scheme.{0}) :
    (properOver S).IsClosedUnderFiniteProducts :=
  CategoryTheory.ObjectProperty.IsClosedUnderFiniteProducts.mk'

variable {X : Scheme.{0}} [IsIntegral X] [CompactSpace X]

/-- A finite affine cover used in the target-specific Chow construction. -/
noncomputable abbrev finiteAffineCover : X.OpenCover :=
  X.affineCover.finiteSubcover

instance : Fintype (finiteAffineCover (X := X)).I₀ := inferInstance

instance (i : (finiteAffineCover (X := X)).I₀) :
    IsAffine ((finiteAffineCover (X := X)).X i) := inferInstance

omit [IsIntegral X] in
lemma finiteAffineCover_opensRange_nonempty
    (i : (finiteAffineCover (X := X)).I₀) :
    Nonempty ((finiteAffineCover (X := X)).f i).opensRange := by
  let y := i.1
  obtain ⟨z, hz⟩ := X.affineCover.covers y
  refine ⟨⟨y, ?_⟩⟩
  change y ∈ Set.range (X.affineCover.f (X.affineCover.idx y))
  exact ⟨z, hz⟩

omit [IsIntegral X] in
lemma finiteAffineCover_source_nonempty
    (i : (finiteAffineCover (X := X)).I₀) :
    Nonempty ((finiteAffineCover (X := X)).X i) := by
  let y := i.1
  obtain ⟨z, -⟩ := X.affineCover.covers y
  exact ⟨z⟩

lemma genericPoint_mem_finiteAffineCover_opensRange
    (i : (finiteAffineCover (X := X)).I₀) :
    genericPoint X ∈ ((finiteAffineCover (X := X)).f i).opensRange := by
  apply ((genericPoint_spec X).mem_open_set_iff
    ((finiteAffineCover (X := X)).f i).opensRange.isOpen).mpr
  simpa using finiteAffineCover_opensRange_nonempty (X := X) i

/-- The common dense open of the finite affine cover used in Chow's lemma. -/
noncomputable def finiteAffineCommonOpen : X.Opens :=
  ⨅ i : (finiteAffineCover (X := X)).I₀,
    ((finiteAffineCover (X := X)).f i).opensRange

lemma genericPoint_mem_finiteAffineCommonOpen :
    genericPoint X ∈ finiteAffineCommonOpen (X := X) := by
  change genericPoint X ∈
    ((finiteAffineCommonOpen (X := X) : X.Opens) : Set X)
  rw [finiteAffineCommonOpen, Opens.coe_iInf]
  exact Set.mem_iInter.mpr
    (genericPoint_mem_finiteAffineCover_opensRange (X := X))

lemma dense_finiteAffineCommonOpen :
    Dense ((finiteAffineCommonOpen (X := X) : X.Opens) : Set X) := by
  rw [dense_iff_closure_eq]
  apply le_antisymm (closure_minimal (by simp) isClosed_univ)
  rw [← genericPoint_closure X]
  exact closure_mono
    (Set.singleton_subset_iff.mpr
      (genericPoint_mem_finiteAffineCommonOpen (X := X)))

omit [IsIntegral X] in
lemma finiteAffineCover_iSup_opensRange :
    ⨆ i : (finiteAffineCover (X := X)).I₀,
      ((finiteAffineCover (X := X)).f i).opensRange = ⊤ :=
  (finiteAffineCover (X := X)).iSup_opensRange

section Proper

variable (g : X ⟶ Spec (CommRingCat.of ℚ)) [IsProper g]

private noncomputable instance
    (i : (finiteAffineCover (X := X)).I₀) :
    Nonempty ((finiteAffineCover (X := X)).X i) :=
  finiteAffineCover_source_nonempty (X := X) i

private noncomputable instance
    (i : (finiteAffineCover (X := X)).I₀) :
    IsIntegral ((finiteAffineCover (X := X)).X i) :=
  isIntegral_of_isOpenImmersion ((finiteAffineCover (X := X)).f i)

/-- The structure morphism of a finite affine chart. -/
noncomputable abbrev finiteAffineChartToSpec
    (i : (finiteAffineCover (X := X)).I₀) :
    (finiteAffineCover (X := X)).X i ⟶ Spec (CommRingCat.of ℚ) :=
  (finiteAffineCover (X := X)).f i ≫ g

/-- The projective closure of a finite affine chart. -/
noncomputable abbrev finiteAffineChartClosure
    (i : (finiteAffineCover (X := X)).I₀) : Scheme.{0} :=
  affineProjectiveClosure (finiteAffineChartToSpec g i)

/-- The closed immersion of a finite affine chart closure into projective
space. -/
noncomputable abbrev finiteAffineChartClosureι
    (i : (finiteAffineCover (X := X)).I₀) :
    finiteAffineChartClosure g i ⟶
      Submission.ProjectiveSpace.scheme ℚ
        (denseAffineDimension (finiteAffineChartToSpec g i)) :=
  affineProjectiveClosureι (finiteAffineChartToSpec g i)

/-- The proper projective structure morphism of a chart closure. -/
noncomputable def finiteAffineChartClosureToSpec
    (i : (finiteAffineCover (X := X)).I₀) :
    finiteAffineChartClosure g i ⟶ Spec (CommRingCat.of ℚ) :=
  finiteAffineChartClosureι g i ≫
    Submission.ProjectiveSpace.toSpec ℚ
      (denseAffineDimension (finiteAffineChartToSpec g i))

instance finiteAffineChartClosureToSpec_isProper
    (i : (finiteAffineCover (X := X)).I₀) :
    IsProper (finiteAffineChartClosureToSpec g i) := by
  dsimp only [finiteAffineChartClosureToSpec]
  infer_instance

/-- Each chart closure is projective over `Spec ℚ`. -/
noncomputable def finiteAffineChartClosureFactorization
    (i : (finiteAffineCover (X := X)).I₀) :
    Submission.ProjectiveMorphisms.Factorization
      (finiteAffineChartClosureToSpec g i) :=
  terminalFactorization
    (finiteAffineChartClosureToSpec g i)
    (denseAffineDimension (finiteAffineChartToSpec g i))
    (finiteAffineChartClosureι g i)
    rfl

/-- The common dense open mapped into a selected affine chart. -/
noncomputable def finiteAffineCommonOpenToChart
    (i : (finiteAffineCover (X := X)).I₀) :
    (finiteAffineCommonOpen (X := X) : Scheme) ⟶
      (finiteAffineCover (X := X)).X i :=
  X.homOfLE (iInf_le _ i) ≫
    ((finiteAffineCover (X := X)).f i).isoOpensRange.inv

omit [IsIntegral X] in
@[reassoc]
lemma finiteAffineCommonOpenToChart_fac
    (i : (finiteAffineCover (X := X)).I₀) :
    finiteAffineCommonOpenToChart (X := X) i ≫
        (finiteAffineCover (X := X)).f i =
      (finiteAffineCommonOpen (X := X) : X.Opens).ι := by
  rw [finiteAffineCommonOpenToChart, Category.assoc,
    Scheme.Hom.isoOpensRange_inv_comp]
  exact X.homOfLE_ι (iInf_le _ i)

/-- The common dense open mapped into one projective chart closure. -/
noncomputable def finiteAffineCommonOpenToClosure
    (i : (finiteAffineCover (X := X)).I₀) :
    (finiteAffineCommonOpen (X := X) : Scheme) ⟶
      finiteAffineChartClosure g i :=
  finiteAffineCommonOpenToChart (X := X) i ≫
    affineToProjectiveClosure (finiteAffineChartToSpec g i)

lemma finiteAffineCommonOpenToClosure_ι
    (i : (finiteAffineCover (X := X)).I₀) :
    finiteAffineCommonOpenToClosure g i ≫
        finiteAffineChartClosureι g i =
      finiteAffineCommonOpenToChart (X := X) i ≫
        affineProjectiveMap (finiteAffineChartToSpec g i) := by
  rw [finiteAffineCommonOpenToClosure, Category.assoc,
    Scheme.Hom.toImage_imageι]

lemma finiteAffineCommonOpenToClosure_toSpec
    (i : (finiteAffineCover (X := X)).I₀) :
    finiteAffineCommonOpenToClosure g i ≫
        finiteAffineChartClosureToSpec g i =
      (finiteAffineCommonOpen (X := X) : X.Opens).ι ≫ g := by
  rw [finiteAffineChartClosureToSpec, ← Category.assoc,
    finiteAffineCommonOpenToClosure_ι, Category.assoc,
    affineProjectiveMap_toSpec]
  change finiteAffineCommonOpenToChart (X := X) i ≫
      ((finiteAffineCover (X := X)).f i ≫ g) =
    (finiteAffineCommonOpen (X := X) : X.Opens).ι ≫ g
  rw [← Category.assoc, finiteAffineCommonOpenToChart_fac]

/-- A chart closure as an object over `Spec ℚ`. -/
noncomputable def finiteAffineChartClosureOver
    (i : (finiteAffineCover (X := X)).I₀) :
    Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk (finiteAffineChartClosureToSpec g i)

/-- The finite product of all projective chart closures over `Spec ℚ`. -/
noncomputable abbrev finiteAffineChartClosureProductOver :
    Over (Spec (CommRingCat.of ℚ)) :=
  ∏ᶜ fun i : (finiteAffineCover (X := X)).I₀ =>
    finiteAffineChartClosureOver g i

/-- The finite product of chart closures is projective over `Spec ℚ`. -/
noncomputable def finiteAffineChartClosureProductFactorization :
    Submission.ProjectiveMorphisms.Factorization
      (finiteAffineChartClosureProductOver g).hom :=
  Submission.ProjectiveMorphisms.factorizationPi
    (fun i : (finiteAffineCover (X := X)).I₀ =>
      finiteAffineChartClosureOver g i)
    (finiteAffineChartClosureFactorization g)

private instance finiteAffineChartClosureProductOver_isProper :
    IsProper (finiteAffineChartClosureProductOver g).hom := by
  exact CategoryTheory.ObjectProperty.prop_product
    (properOver (Spec (CommRingCat.of ℚ)))
    (fun i => finiteAffineChartClosureToSpec_isProper g i)

/-- The common dense open as an object over `Spec ℚ`. -/
noncomputable def finiteAffineCommonOpenOver :
    Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk ((finiteAffineCommonOpen (X := X) : X.Opens).ι ≫ g)

/-- The diagonal map from the common dense open to the product of all chart
closures. -/
noncomputable def finiteAffineCommonOpenDiagonalOver :
    finiteAffineCommonOpenOver g ⟶
      finiteAffineChartClosureProductOver g :=
  Limits.Pi.lift fun i =>
    Over.homMk (finiteAffineCommonOpenToClosure g i)
      (finiteAffineCommonOpenToClosure_toSpec g i)

/-- The underlying diagonal map of schemes. -/
noncomputable abbrev finiteAffineCommonOpenDiagonal :
    (finiteAffineCommonOpen (X := X) : Scheme) ⟶
      (finiteAffineChartClosureProductOver g).left :=
  (finiteAffineCommonOpenDiagonalOver g).left

private instance finiteAffineCommonOpenDiagonal_isImmersion :
    IsImmersion (finiteAffineCommonOpenDiagonal g) := by
  let i := (finiteAffineCover (X := X)).idx (genericPoint X)
  let p :=
    (Limits.Pi.π
      (fun i : (finiteAffineCover (X := X)).I₀ =>
        finiteAffineChartClosureOver g i) i)
  have hp :
      finiteAffineCommonOpenDiagonalOver g ≫ p =
        Over.homMk (finiteAffineCommonOpenToClosure g i)
          (finiteAffineCommonOpenToClosure_toSpec g i) := by
    rw [finiteAffineCommonOpenDiagonalOver, Limits.Pi.lift_comp_π]
  have h :
      finiteAffineCommonOpenDiagonal g ≫ p.left =
        finiteAffineCommonOpenToClosure g i :=
    congrArg Over.Hom.left hp
  haveI : IsImmersion
      (finiteAffineCommonOpenDiagonal g ≫ p.left) := by
    rw [h]
    dsimp only [finiteAffineCommonOpenToClosure]
    haveI : IsOpenImmersion
        (finiteAffineCommonOpenToChart (X := X) i) := by
      dsimp only [finiteAffineCommonOpenToChart]
      infer_instance
    haveI : IsOpenImmersion
        (affineToProjectiveClosure (finiteAffineChartToSpec g i)) :=
      inferInstance
    exact MorphismProperty.comp_mem (@IsImmersion)
      (finiteAffineCommonOpenToChart (X := X) i)
      (affineToProjectiveClosure (finiteAffineChartToSpec g i))
      inferInstance inferInstance
  exact IsImmersion.of_comp
    (finiteAffineCommonOpenDiagonal g) p.left

/-- The closure of the common dense open in the finite product of projective
chart closures. -/
noncomputable abbrev finiteAffineDiagonalClosure : Scheme.{0} :=
  (finiteAffineCommonOpenDiagonal g).image

/-- The closed immersion of the diagonal closure into the product. -/
noncomputable abbrev finiteAffineDiagonalClosureι :
    finiteAffineDiagonalClosure g ⟶
      (finiteAffineChartClosureProductOver g).left :=
  (finiteAffineCommonOpenDiagonal g).imageι

instance finiteAffineDiagonalClosureι_isClosedImmersion :
    IsClosedImmersion (finiteAffineDiagonalClosureι g) := inferInstance

/-- The structure morphism of the diagonal closure. -/
noncomputable def finiteAffineDiagonalClosureToSpec :
    finiteAffineDiagonalClosure g ⟶ Spec (CommRingCat.of ℚ) :=
  finiteAffineDiagonalClosureι g ≫
    (finiteAffineChartClosureProductOver g).hom

/-- The diagonal closure is projective over `Spec ℚ`. -/
noncomputable def finiteAffineDiagonalClosureFactorization :
    Submission.ProjectiveMorphisms.Factorization
      (finiteAffineDiagonalClosureToSpec g) := by
  let F := finiteAffineChartClosureProductFactorization g
  let i :=
    finiteAffineDiagonalClosureι g ≫
      Submission.ProjectiveMorphisms.topChartImmersion F
  haveI : IsClosedImmersion i := by
    dsimp only [i]
    infer_instance
  exact terminalFactorization
    (finiteAffineDiagonalClosureToSpec g)
    (Submission.ProjectiveMorphisms.topChartFactorization F).dimension
    i (by
      dsimp only [i, finiteAffineDiagonalClosureToSpec]
      rw [Category.assoc,
        Submission.ProjectiveMorphisms.topChartImmersion_fac])

private lemma isReduced_stalk_of_reduced_components
    {Y : TopCat} (P : TopCat.Presheaf CommRingCat Y)
    [∀ U, _root_.IsReduced (P.obj U)] (y : Y) :
    _root_.IsReduced ((TopCat.Presheaf.stalkFunctor CommRingCat y).obj P) := by
  constructor
  rintro z ⟨n, hn⟩
  obtain ⟨U, hyU, s, rfl⟩ := P.exists_germ_eq z
  change (P.germ U y hyU) s ^ n = 0 at hn
  have hn' :
      (P.germ U y hyU) (s ^ n) =
        (P.germ U y hyU) 0 := by
    simpa only [map_pow, map_zero] using hn
  obtain ⟨V, hyV, iU, iV,
      (h : P.map iU.op (s ^ n) = P.map iV.op 0)⟩ :=
    P.germ_eq y hyU hyU _ 0 hn'
  rw [map_pow, map_zero] at h
  replace h := (IsNilpotent.mk _ _ h).eq_zero
  rw [← P.germ_res iU y hyV, CommRingCat.comp_apply, h, map_zero]

private noncomputable instance finiteAffineCommonOpenDiagonal_quasiCompact :
    QuasiCompact (finiteAffineCommonOpenDiagonal g) := by
  let U := finiteAffineCommonOpen (X := X)
  letI : AlgebraicGeometry.IsNoetherian X :=
    Submission.isNoetherian_of_isProper_toSpec_rat g
  letI : NoetherianSpace (U : Scheme) :=
    U.ι.isOpenEmbedding.isInducing.noetherianSpace
  infer_instance

instance finiteAffineDiagonalClosure_isReduced :
    IsReduced (finiteAffineDiagonalClosure g) := by
  let U := finiteAffineCommonOpen (X := X)
  let j := finiteAffineCommonOpenDiagonal g
  let P :=
    (TopCat.Presheaf.pushforward CommRingCat j.toImage.base).obj
      (U : Scheme).presheaf
  letI : ∀ V, _root_.IsReduced (P.obj V) := fun V => by
    change _root_.IsReduced Γ((U : Scheme), j.toImage ⁻¹ᵁ V.unop)
    infer_instance
  letI : ∀ x : finiteAffineDiagonalClosure g,
      _root_.IsReduced ((finiteAffineDiagonalClosure g).presheaf.stalk x) :=
    fun x => by
      letI : _root_.IsReduced
          ((TopCat.Presheaf.stalkFunctor CommRingCat x).obj P) :=
        isReduced_stalk_of_reduced_components P x
      exact isReduced_of_injective _ (j.stalkFunctor_toImage_injective x)
  exact isReduced_of_isReduced_stalk (X := finiteAffineDiagonalClosure g)

private noncomputable instance finiteAffineDiagonalClosure_irreducibleSpace :
    IrreducibleSpace (finiteAffineDiagonalClosure g) := by
  let U := finiteAffineCommonOpen (X := X)
  letI : Nonempty (U : Scheme) :=
    ⟨⟨genericPoint X,
      genericPoint_mem_finiteAffineCommonOpen (X := X)⟩⟩
  letI : IsIntegral (U : Scheme) :=
    isIntegral_of_isOpenImmersion U.ι
  let j := finiteAffineCommonOpenDiagonal g
  have hRange : IsIrreducible (Set.range j) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ U).image
      j j.continuous.continuousOn
  have hSupport : IsIrreducible
      (j.ker.support :
        Set (finiteAffineChartClosureProductOver g).left) := by
    rw [Scheme.Hom.support_ker]
    exact hRange.closure
  change IrreducibleSpace {x // x ∈ j.ker.support}
  exact Subtype.irreducibleSpace hSupport

instance finiteAffineDiagonalClosure_isIntegral :
    IsIntegral (finiteAffineDiagonalClosure g) :=
  isIntegral_of_irreducibleSpace_of_isReduced _

/-- The projection from the diagonal closure to one chart closure. -/
noncomputable def finiteAffineDiagonalProjection
    (i : (finiteAffineCover (X := X)).I₀) :
    finiteAffineDiagonalClosure g ⟶ finiteAffineChartClosure g i :=
  finiteAffineDiagonalClosureι g ≫
    (Limits.Pi.π
      (fun i : (finiteAffineCover (X := X)).I₀ =>
        finiteAffineChartClosureOver g i) i).left

instance finiteAffineDiagonalProjection_isProper
    (i : (finiteAffineCover (X := X)).I₀) :
    IsProper (finiteAffineDiagonalProjection g i) := by
  let p :=
    Limits.Pi.π
      (fun i : (finiteAffineCover (X := X)).I₀ =>
        finiteAffineChartClosureOver g i) i
  haveI : IsProper (finiteAffineChartClosureOver g i).hom := by
    change IsProper (finiteAffineChartClosureToSpec g i)
    infer_instance
  haveI : IsSeparated (finiteAffineChartClosureOver g i).hom :=
    IsProper.toIsSeparated
  haveI : IsProper (p.left ≫
      (finiteAffineChartClosureOver g i).hom) := by
    rw [p.w]
    infer_instance
  haveI : IsProper p.left :=
    AlgebraicGeometry.IsProper.of_comp p.left
      (finiteAffineChartClosureOver g i).hom
  have h : IsProper (finiteAffineDiagonalClosureι g ≫ p.left) :=
    inferInstance
  exact h

lemma finiteAffineCommonOpenDiagonal_projection
    (i : (finiteAffineCover (X := X)).I₀) :
    (finiteAffineCommonOpenDiagonal g).toImage ≫
        finiteAffineDiagonalProjection g i =
      finiteAffineCommonOpenToClosure g i := by
  rw [finiteAffineDiagonalProjection, ← Category.assoc,
    Scheme.Hom.toImage_imageι]
  have h :
      finiteAffineCommonOpenDiagonalOver g ≫
          Limits.Pi.π
            (fun i : (finiteAffineCover (X := X)).I₀ =>
              finiteAffineChartClosureOver g i) i =
        Over.homMk (finiteAffineCommonOpenToClosure g i)
          (finiteAffineCommonOpenToClosure_toSpec g i) := by
    rw [finiteAffineCommonOpenDiagonalOver, Limits.Pi.lift_comp_π]
  exact congrArg Over.Hom.left h

/-- The affine chart inside its projective closure. -/
noncomputable abbrev finiteAffineChartOpen
    (i : (finiteAffineCover (X := X)).I₀) :
    (finiteAffineChartClosure g i).Opens :=
  (affineToProjectiveClosure (finiteAffineChartToSpec g i)).opensRange

/-- The inverse image of one affine chart in the diagonal closure. -/
noncomputable abbrev finiteAffineChowChartOpen
    (i : (finiteAffineCover (X := X)).I₀) :
    (finiteAffineDiagonalClosure g).Opens :=
  finiteAffineDiagonalProjection g i ⁻¹ᵁ finiteAffineChartOpen g i

/-- The open part of the diagonal closure used in Chow's lemma. -/
noncomputable abbrev finiteAffineChowOpen :
    (finiteAffineDiagonalClosure g).Opens :=
  ⨆ i : (finiteAffineCover (X := X)).I₀,
    finiteAffineChowChartOpen g i

/-- The canonical cover of the Chow open by the inverse images of the affine
charts. -/
noncomputable abbrev finiteAffineChowOpenCover :
    (finiteAffineChowOpen g : Scheme).OpenCover :=
  Scheme.Opens.iSupOpenCover (finiteAffineChowChartOpen g)

/-- The map from one Chow chart to the corresponding affine chart of `X`. -/
noncomputable def finiteAffineChowChartToAffine
    (i : (finiteAffineCover (X := X)).I₀) :
    (finiteAffineChowChartOpen g i : Scheme) ⟶
      (finiteAffineCover (X := X)).X i :=
  morphismRestrict (finiteAffineDiagonalProjection g i)
      (finiteAffineChartOpen g i) ≫
    (affineToProjectiveClosure
      (finiteAffineChartToSpec g i)).isoOpensRange.inv

instance finiteAffineChowChartToAffine_isProper
    (i : (finiteAffineCover (X := X)).I₀) :
    IsProper (finiteAffineChowChartToAffine g i) := by
  dsimp only [finiteAffineChowChartToAffine]
  infer_instance

/-- The local morphism from one Chow chart to `X`. -/
noncomputable def finiteAffineChowChartToX
    (i : (finiteAffineCover (X := X)).I₀) :
    (finiteAffineChowChartOpen g i : Scheme) ⟶ X :=
  finiteAffineChowChartToAffine g i ≫
    (finiteAffineCover (X := X)).f i

lemma finiteAffineChowChartToAffine_toClosure
    (i : (finiteAffineCover (X := X)).I₀) :
    finiteAffineChowChartToAffine g i ≫
        affineToProjectiveClosure (finiteAffineChartToSpec g i) =
      (finiteAffineChowChartOpen g i).ι ≫
        finiteAffineDiagonalProjection g i := by
  rw [finiteAffineChowChartToAffine, Category.assoc,
    Scheme.Hom.isoOpensRange_inv_comp,
    morphismRestrict_ι]

private lemma finiteAffineCommonOpenDiagonal_range_le_chart
    (i : (finiteAffineCover (X := X)).I₀) :
    Set.range (finiteAffineCommonOpenDiagonal g).toImage ⊆
      Set.range (finiteAffineChowChartOpen g i).ι := by
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨(finiteAffineCommonOpenDiagonal g).toImage x, ?_⟩, rfl⟩
  change finiteAffineDiagonalProjection g i
      ((finiteAffineCommonOpenDiagonal g).toImage x) ∈
    finiteAffineChartOpen g i
  change finiteAffineDiagonalProjection g i
      ((finiteAffineCommonOpenDiagonal g).toImage x) ∈
    Set.range (affineToProjectiveClosure (finiteAffineChartToSpec g i))
  refine ⟨finiteAffineCommonOpenToChart (X := X) i x, ?_⟩
  change finiteAffineCommonOpenToClosure g i x =
    ((finiteAffineCommonOpenDiagonal g).toImage ≫
      finiteAffineDiagonalProjection g i) x
  exact congrArg (fun h => h x)
    (finiteAffineCommonOpenDiagonal_projection g i).symm

/-- The dense common open lifted into one Chow chart. -/
noncomputable def finiteAffineCommonOpenToChowChart
    (i : (finiteAffineCover (X := X)).I₀) :
    (finiteAffineCommonOpen (X := X) : Scheme) ⟶
      (finiteAffineChowChartOpen g i : Scheme) :=
  IsOpenImmersion.lift (finiteAffineChowChartOpen g i).ι
    (finiteAffineCommonOpenDiagonal g).toImage
    (finiteAffineCommonOpenDiagonal_range_le_chart g i)

@[reassoc]
lemma finiteAffineCommonOpenToChowChart_ι
    (i : (finiteAffineCover (X := X)).I₀) :
    finiteAffineCommonOpenToChowChart g i ≫
        (finiteAffineChowChartOpen g i).ι =
      (finiteAffineCommonOpenDiagonal g).toImage :=
  IsOpenImmersion.lift_fac _ _ _

lemma finiteAffineCommonOpenToChowChart_toAffine
    (i : (finiteAffineCover (X := X)).I₀) :
    finiteAffineCommonOpenToChowChart g i ≫
        finiteAffineChowChartToAffine g i =
      finiteAffineCommonOpenToChart (X := X) i := by
  rw [← cancel_mono
    (affineToProjectiveClosure (finiteAffineChartToSpec g i)),
    Category.assoc, finiteAffineChowChartToAffine_toClosure,
    ← Category.assoc, finiteAffineCommonOpenToChowChart_ι,
    finiteAffineCommonOpenDiagonal_projection]
  rfl

lemma finiteAffineCommonOpenToChowChart_toX
    (i : (finiteAffineCover (X := X)).I₀) :
    finiteAffineCommonOpenToChowChart g i ≫
        finiteAffineChowChartToX g i =
      (finiteAffineCommonOpen (X := X) : X.Opens).ι := by
  rw [finiteAffineChowChartToX, ← Category.assoc,
    finiteAffineCommonOpenToChowChart_toAffine,
    finiteAffineCommonOpenToChart_fac]

/-- The common dense open mapped into the intersection of two Chow charts. -/
noncomputable def finiteAffineCommonOpenToChowOverlap
    (i j : (finiteAffineCover (X := X)).I₀) :
    (finiteAffineCommonOpen (X := X) : Scheme) ⟶
      Limits.pullback
        ((finiteAffineChowOpenCover g).f i)
        ((finiteAffineChowOpenCover g).f j) :=
  Limits.pullback.lift
    (finiteAffineCommonOpenToChowChart g i)
    (finiteAffineCommonOpenToChowChart g j) (by
      rw [← cancel_mono (finiteAffineChowOpen g).ι]
      rw [Category.assoc, Category.assoc]
      change finiteAffineCommonOpenToChowChart g i ≫
          ((finiteAffineDiagonalClosure g).homOfLE
            (le_iSup (finiteAffineChowChartOpen g) i) ≫
              (finiteAffineChowOpen g).ι) =
        finiteAffineCommonOpenToChowChart g j ≫
          ((finiteAffineDiagonalClosure g).homOfLE
            (le_iSup (finiteAffineChowChartOpen g) j) ≫
              (finiteAffineChowOpen g).ι)
      rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι,
        finiteAffineCommonOpenToChowChart_ι,
        finiteAffineCommonOpenToChowChart_ι])

private noncomputable instance
    finiteAffineCommonOpenToChowChart_isDominant
    (i : (finiteAffineCover (X := X)).I₀) :
    IsDominant (finiteAffineCommonOpenToChowChart g i) := by
  haveI : IsDominant
      (finiteAffineCommonOpenToChowChart g i ≫
        (finiteAffineChowChartOpen g i).ι) := by
    simpa only [finiteAffineCommonOpenToChowChart_ι] using
      (inferInstance : IsDominant (finiteAffineCommonOpenDiagonal g).toImage)
  exact IsDominant.of_comp_of_isOpenImmersion
    (finiteAffineCommonOpenToChowChart g i)
    (finiteAffineChowChartOpen g i).ι

private noncomputable instance
    finiteAffineCommonOpenToChowOverlap_isDominant
    (i j : (finiteAffineCover (X := X)).I₀) :
    IsDominant (finiteAffineCommonOpenToChowOverlap g i j) := by
  have hp :
      finiteAffineCommonOpenToChowOverlap g i j ≫
          Limits.pullback.fst
            ((finiteAffineChowOpenCover g).f i)
            ((finiteAffineChowOpenCover g).f j) =
        finiteAffineCommonOpenToChowChart g i := by
    rw [finiteAffineCommonOpenToChowOverlap,
      Limits.pullback.lift_fst]
  haveI : IsDominant
      (finiteAffineCommonOpenToChowOverlap g i j ≫
        Limits.pullback.fst
          ((finiteAffineChowOpenCover g).f i)
          ((finiteAffineChowOpenCover g).f j)) := by
    rw [hp]
    exact finiteAffineCommonOpenToChowChart_isDominant (g := g) i
  exact IsDominant.of_comp_of_isOpenImmersion
    (finiteAffineCommonOpenToChowOverlap g i j)
    (Limits.pullback.fst
      ((finiteAffineChowOpenCover g).f i)
      ((finiteAffineChowOpenCover g).f j))

lemma finiteAffineChowChartToX_compat
    (i j : (finiteAffineCover (X := X)).I₀) :
    Limits.pullback.fst
        ((finiteAffineChowOpenCover g).f i)
        ((finiteAffineChowOpenCover g).f j) ≫
        finiteAffineChowChartToX g i =
      Limits.pullback.snd
        ((finiteAffineChowOpenCover g).f i)
        ((finiteAffineChowOpenCover g).f j) ≫
        finiteAffineChowChartToX g j := by
  let P := Limits.pullback
    ((finiteAffineChowOpenCover g).f i)
    ((finiteAffineChowOpenCover g).f j)
  letI : IsReduced ((finiteAffineChowOpenCover g).X i) := by
    change IsReduced (finiteAffineChowChartOpen g i : Scheme)
    infer_instance
  letI : IsReduced P :=
    isReduced_of_isOpenImmersion
      (Limits.pullback.fst
        ((finiteAffineChowOpenCover g).f i)
        ((finiteAffineChowOpenCover g).f j))
  letI : X.IsSeparated := ⟨by
    rw [← Limits.terminal.comp_from g]
    infer_instance⟩
  apply ext_of_isDominant
    (finiteAffineCommonOpenToChowOverlap g i j)
  · calc
      finiteAffineCommonOpenToChowOverlap g i j ≫
          (Limits.pullback.fst
            ((finiteAffineChowOpenCover g).f i)
            ((finiteAffineChowOpenCover g).f j) ≫
              finiteAffineChowChartToX g i) =
        finiteAffineCommonOpenToChowChart g i ≫
          finiteAffineChowChartToX g i := by
            rw [← Category.assoc,
              finiteAffineCommonOpenToChowOverlap,
              Limits.pullback.lift_fst]
      _ = (finiteAffineCommonOpen (X := X) : X.Opens).ι :=
        finiteAffineCommonOpenToChowChart_toX g i
      _ = finiteAffineCommonOpenToChowChart g j ≫
          finiteAffineChowChartToX g j :=
        (finiteAffineCommonOpenToChowChart_toX g j).symm
      _ = finiteAffineCommonOpenToChowOverlap g i j ≫
          (Limits.pullback.snd
            ((finiteAffineChowOpenCover g).f i)
            ((finiteAffineChowOpenCover g).f j) ≫
              finiteAffineChowChartToX g j) := by
            rw [← Category.assoc,
              finiteAffineCommonOpenToChowOverlap,
              Limits.pullback.lift_snd]

/-- The Chow morphism obtained by gluing the chart projections. -/
noncomputable def finiteAffineChowToX :
    (finiteAffineChowOpen g : Scheme) ⟶ X :=
  (finiteAffineChowOpenCover g).glueMorphisms
    (finiteAffineChowChartToX g)
    (finiteAffineChowChartToX_compat g)

@[reassoc]
lemma finiteAffineChowOpenCover_ι_toX
    (i : (finiteAffineCover (X := X)).I₀) :
    (finiteAffineChowOpenCover g).f i ≫ finiteAffineChowToX g =
      finiteAffineChowChartToX g i :=
  (finiteAffineChowOpenCover g).ι_glueMorphisms _ _ i

/-- The `i`th affine target chart. -/
noncomputable abbrev finiteAffineTargetChartOpen
    (i : (finiteAffineCover (X := X)).I₀) :
    X.Opens :=
  ((finiteAffineCover (X := X)).f i).opensRange

/-- Inside the `j`th Chow chart, the inverse image of the `i`th affine target
chart. -/
noncomputable abbrev finiteAffineChowChartOverlap
    (i j : (finiteAffineCover (X := X)).I₀) :
    (finiteAffineChowChartOpen g j : Scheme).Opens :=
  finiteAffineChowChartToX g j ⁻¹ᵁ finiteAffineTargetChartOpen (X := X) i

private lemma finiteAffineCommonOpen_range_le_chartOverlap
    (i j : (finiteAffineCover (X := X)).I₀) :
    Set.range (finiteAffineCommonOpenToChowChart g j) ⊆
      Set.range (finiteAffineChowChartOverlap g i j).ι := by
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨finiteAffineCommonOpenToChowChart g j x, ?_⟩, rfl⟩
  change finiteAffineChowChartToX g j
      (finiteAffineCommonOpenToChowChart g j x) ∈
    Set.range ((finiteAffineCover (X := X)).f i)
  refine ⟨finiteAffineCommonOpenToChart (X := X) i x, ?_⟩
  calc
    (finiteAffineCover (X := X)).f i
        (finiteAffineCommonOpenToChart (X := X) i x) =
      (finiteAffineCommonOpen (X := X) : X.Opens).ι x := by
        exact congrArg (fun k => k x)
          (finiteAffineCommonOpenToChart_fac (X := X) i)
    _ = finiteAffineChowChartToX g j
        (finiteAffineCommonOpenToChowChart g j x) := by
      exact (congrArg (fun k => k x)
        (finiteAffineCommonOpenToChowChart_toX g j)).symm

/-- The common dense open lifted into the chartwise inverse image
`Vⱼ ∩ π⁻¹(Uᵢ)`. -/
noncomputable def finiteAffineCommonOpenToChowChartOverlap
    (i j : (finiteAffineCover (X := X)).I₀) :
    (finiteAffineCommonOpen (X := X) : Scheme) ⟶
      (finiteAffineChowChartOverlap g i j : Scheme) :=
  IsOpenImmersion.lift (finiteAffineChowChartOverlap g i j).ι
    (finiteAffineCommonOpenToChowChart g j)
    (finiteAffineCommonOpen_range_le_chartOverlap g i j)

@[reassoc]
lemma finiteAffineCommonOpenToChowChartOverlap_ι
    (i j : (finiteAffineCover (X := X)).I₀) :
    finiteAffineCommonOpenToChowChartOverlap g i j ≫
        (finiteAffineChowChartOverlap g i j).ι =
      finiteAffineCommonOpenToChowChart g j :=
  IsOpenImmersion.lift_fac _ _ _

private noncomputable instance
    finiteAffineCommonOpenToChowChartOverlap_isDominant
    (i j : (finiteAffineCover (X := X)).I₀) :
    IsDominant (finiteAffineCommonOpenToChowChartOverlap g i j) := by
  haveI : IsDominant
      (finiteAffineCommonOpenToChowChartOverlap g i j ≫
        (finiteAffineChowChartOverlap g i j).ι) := by
    rw [finiteAffineCommonOpenToChowChartOverlap_ι]
    exact finiteAffineCommonOpenToChowChart_isDominant (g := g) j
  exact IsDominant.of_comp_of_isOpenImmersion
    (finiteAffineCommonOpenToChowChartOverlap g i j)
    (finiteAffineChowChartOverlap g i j).ι

/-- The projection from `Vⱼ ∩ π⁻¹(Uᵢ)` to the `i`th projective closure. -/
noncomputable def finiteAffineChowChartOverlapToClosure
    (i j : (finiteAffineCover (X := X)).I₀) :
    (finiteAffineChowChartOverlap g i j : Scheme) ⟶
      finiteAffineChartClosure g i :=
  (finiteAffineChowChartOverlap g i j).ι ≫
    (finiteAffineChowChartOpen g j).ι ≫
      finiteAffineDiagonalProjection g i

/-- The same map, factored through the affine chart `Uᵢ`. -/
noncomputable def finiteAffineChowChartOverlapViaAffine
    (i j : (finiteAffineCover (X := X)).I₀) :
    (finiteAffineChowChartOverlap g i j : Scheme) ⟶
      finiteAffineChartClosure g i :=
  morphismRestrict
      (finiteAffineChowChartToX g j)
      (finiteAffineTargetChartOpen (X := X) i) ≫
    ((finiteAffineCover (X := X)).f i).isoOpensRange.inv ≫
      affineToProjectiveClosure (finiteAffineChartToSpec g i)

lemma finiteAffineChowChartOverlap_maps_eq
    (i j : (finiteAffineCover (X := X)).I₀) :
    finiteAffineChowChartOverlapToClosure g i j =
      finiteAffineChowChartOverlapViaAffine g i j := by
  letI : (finiteAffineChartClosure g i).IsSeparated := ⟨by
    rw [← Limits.terminal.comp_from
      (finiteAffineChartClosureToSpec g i)]
    infer_instance⟩
  apply ext_of_isDominant
    (finiteAffineCommonOpenToChowChartOverlap g i j)
  rw [finiteAffineChowChartOverlapToClosure,
    finiteAffineChowChartOverlapViaAffine]
  have hleft :
      finiteAffineCommonOpenToChowChartOverlap g i j ≫
          ((finiteAffineChowChartOverlap g i j).ι ≫
            (finiteAffineChowChartOpen g j).ι ≫
              finiteAffineDiagonalProjection g i) =
        finiteAffineCommonOpenToClosure g i := by
    rw [← Category.assoc,
      finiteAffineCommonOpenToChowChartOverlap_ι,
      ← Category.assoc,
      finiteAffineCommonOpenToChowChart_ι,
      finiteAffineCommonOpenDiagonal_projection]
  rw [hleft]
  let q :
      (finiteAffineCommonOpen (X := X) : Scheme) ⟶
        (finiteAffineCover (X := X)).X i :=
    finiteAffineCommonOpenToChowChartOverlap g i j ≫
      morphismRestrict
        (finiteAffineChowChartToX g j)
        (finiteAffineTargetChartOpen (X := X) i) ≫
      ((finiteAffineCover (X := X)).f i).isoOpensRange.inv
  let r :
      (finiteAffineCommonOpen (X := X) : Scheme) ⟶
        (finiteAffineCover (X := X)).X i :=
    finiteAffineCommonOpenToChart (X := X) i
  have hqr : q = r := by
    apply (cancel_mono ((finiteAffineCover (X := X)).f i)).1
    calc
      q ≫ (finiteAffineCover (X := X)).f i =
          finiteAffineCommonOpenToChowChartOverlap g i j ≫
            morphismRestrict
              (finiteAffineChowChartToX g j)
              (finiteAffineTargetChartOpen (X := X) i) ≫
            (((finiteAffineCover (X := X)).f i).isoOpensRange.inv ≫
              (finiteAffineCover (X := X)).f i) := by
                simp only [q, Category.assoc]
      _ = finiteAffineCommonOpenToChowChartOverlap g i j ≫
          morphismRestrict
            (finiteAffineChowChartToX g j)
            (finiteAffineTargetChartOpen (X := X) i) ≫
          (finiteAffineTargetChartOpen (X := X) i).ι := by
            rw [Scheme.Hom.isoOpensRange_inv_comp]
      _ = finiteAffineCommonOpenToChowChartOverlap g i j ≫
          (finiteAffineChowChartOverlap g i j).ι ≫
          finiteAffineChowChartToX g j := by
            rw [morphismRestrict_ι]
      _ = finiteAffineCommonOpenToChowChart g j ≫
          finiteAffineChowChartToX g j := by
            rw [← Category.assoc,
              finiteAffineCommonOpenToChowChartOverlap_ι]
      _ = (finiteAffineCommonOpen (X := X) : X.Opens).ι :=
        finiteAffineCommonOpenToChowChart_toX g j
      _ = r ≫ (finiteAffineCover (X := X)).f i := by
        exact (finiteAffineCommonOpenToChart_fac (X := X) i).symm
  simpa only [finiteAffineCommonOpenToClosure,
    finiteAffineChowChartOverlapViaAffine, q, r, Category.assoc] using
    congrArg
      (fun k => k ≫
        affineToProjectiveClosure (finiteAffineChartToSpec g i))
      hqr.symm

@[reassoc]
lemma finiteAffineChowOpenCover_ι_toClosure
    (i : (finiteAffineCover (X := X)).I₀) :
    (finiteAffineChowOpenCover g).f i ≫
        (finiteAffineChowOpen g).ι =
      (finiteAffineChowChartOpen g i).ι := by
  change
    (finiteAffineDiagonalClosure g).homOfLE
        (le_iSup (finiteAffineChowChartOpen g) i) ≫
      (finiteAffineChowOpen g).ι =
    (finiteAffineChowChartOpen g i).ι
  exact (finiteAffineDiagonalClosure g).homOfLE_ι
    (le_iSup (finiteAffineChowChartOpen g) i)

/-- The inverse image of the `i`th affine target chart under the glued Chow
morphism is exactly the `i`th Chow chart. -/
lemma finiteAffineChowToX_preimage_targetChart
    (i : (finiteAffineCover (X := X)).I₀) :
    finiteAffineChowToX g ⁻¹ᵁ finiteAffineTargetChartOpen (X := X) i =
      ((finiteAffineChowOpenCover g).f i).opensRange := by
  apply TopologicalSpace.Opens.ext
  ext y
  constructor
  · intro hy
    let j := (finiteAffineChowOpenCover g).idx y
    obtain ⟨x, hx⟩ := (finiteAffineChowOpenCover g).covers y
    have hxmap :
        finiteAffineChowChartToX g j x =
          finiteAffineChowToX g y := by
      calc
        finiteAffineChowChartToX g j x =
            finiteAffineChowToX g
              ((finiteAffineChowOpenCover g).f j x) := by
          exact congrArg (fun k => k x)
            (finiteAffineChowOpenCover_ι_toX g j).symm
        _ = finiteAffineChowToX g y := congrArg _ hx
    have hxU :
        finiteAffineChowChartToX g j x ∈
          finiteAffineTargetChartOpen (X := X) i := by
      rw [hxmap]
      exact hy
    let xW : finiteAffineChowChartOverlap g i j := ⟨x, hxU⟩
    have hmap := congrArg (fun k => k xW)
      (finiteAffineChowChartOverlap_maps_eq g i j)
    change
      finiteAffineDiagonalProjection g i
          ((finiteAffineChowChartOpen g j).ι
            ((finiteAffineChowChartOverlap g i j).ι xW)) =
        affineToProjectiveClosure (finiteAffineChartToSpec g i)
          ((morphismRestrict
            (finiteAffineChowChartToX g j)
            (finiteAffineTargetChartOpen (X := X) i) ≫
              ((finiteAffineCover (X := X)).f i).isoOpensRange.inv) xW)
      at hmap
    have hpoint :
        (finiteAffineChowChartOpen g j).ι
            ((finiteAffineChowChartOverlap g i j).ι xW) =
          (finiteAffineChowOpen g).ι y := by
      calc
        (finiteAffineChowChartOpen g j).ι
            ((finiteAffineChowChartOverlap g i j).ι xW) =
            (finiteAffineChowChartOpen g j).ι x := rfl
        _ = (finiteAffineChowOpen g).ι
            ((finiteAffineChowOpenCover g).f j x) := by
              exact (congrArg (fun k => k x)
                (finiteAffineChowOpenCover_ι_toClosure g j)).symm
        _ = (finiteAffineChowOpen g).ι y := congrArg _ hx
    have hchart :
        finiteAffineDiagonalProjection g i
            ((finiteAffineChowOpen g).ι y) ∈
          finiteAffineChartOpen g i := by
      refine ⟨
        ((morphismRestrict
          (finiteAffineChowChartToX g j)
          (finiteAffineTargetChartOpen (X := X) i) ≫
            ((finiteAffineCover (X := X)).f i).isoOpensRange.inv) xW),
        ?_⟩
      rw [← hmap, hpoint]
    let z : finiteAffineChowChartOpen g i :=
      ⟨(finiteAffineChowOpen g).ι y, hchart⟩
    refine ⟨z, ?_⟩
    apply (finiteAffineChowOpen g).ι.injective
    calc
      (finiteAffineChowOpen g).ι
          ((finiteAffineChowOpenCover g).f i z) =
        (finiteAffineChowChartOpen g i).ι z := by
          exact congrArg (fun k => k z)
            (finiteAffineChowOpenCover_ι_toClosure g i)
      _ = (finiteAffineChowOpen g).ι y := rfl
  · rintro ⟨x, rfl⟩
    show finiteAffineChowToX g
        ((finiteAffineChowOpenCover g).f i x) ∈
      Set.range ((finiteAffineCover (X := X)).f i)
    refine ⟨finiteAffineChowChartToAffine g i x, ?_⟩
    calc
      (finiteAffineCover (X := X)).f i
          (finiteAffineChowChartToAffine g i x) =
        finiteAffineChowChartToX g i x := rfl
      _ = finiteAffineChowToX g
          ((finiteAffineChowOpenCover g).f i x) := by
        exact (congrArg (fun k => k x)
          (finiteAffineChowOpenCover_ι_toX g i)).symm

/-- The proper chart map is isomorphic to the restriction of the glued Chow
morphism over the corresponding affine target chart. -/
noncomputable def finiteAffineChowChartRestrictIso
    (i : (finiteAffineCover (X := X)).I₀) :
    Arrow.mk (finiteAffineChowChartToAffine g i) ≅
      Arrow.mk
        (finiteAffineChowToX g ∣_
          finiteAffineTargetChartOpen (X := X) i) := by
  let U := finiteAffineTargetChartOpen (X := X) i
  let V := finiteAffineChowToX g ⁻¹ᵁ U
  let jMap :
      (finiteAffineChowChartOpen g i : Scheme) ⟶
        (finiteAffineChowOpen g : Scheme) :=
    (finiteAffineDiagonalClosure g).homOfLE
      (le_iSup (finiteAffineChowChartOpen g) i)
  letI : IsOpenImmersion jMap := inferInstance
  have hCover :
      (finiteAffineChowOpenCover g).f i = jMap := rfl
  have hPreimage : V = jMap.opensRange := by
    apply TopologicalSpace.Opens.ext
    calc
      (V : Set (finiteAffineChowOpen g)) =
          (((finiteAffineChowOpenCover g).f i).opensRange :
            Set (finiteAffineChowOpen g)) :=
        congrArg
          (fun W : (finiteAffineChowOpen g : Scheme).Opens =>
            (W : Set (finiteAffineChowOpen g)))
          (finiteAffineChowToX_preimage_targetChart g i)
      _ = Set.range ((finiteAffineChowOpenCover g).f i) :=
        Scheme.Hom.coe_opensRange _
      _ = Set.range jMap := by
        rw [hCover]
        rfl
      _ = (jMap.opensRange : Set (finiteAffineChowOpen g)) :=
        (Scheme.Hom.coe_opensRange _).symm
  have hChart :
      jMap ≫ finiteAffineChowToX g =
        finiteAffineChowChartToX g i := by
    rw [← hCover]
    exact finiteAffineChowOpenCover_ι_toX g i
  let eSource :
      (finiteAffineChowChartOpen g i : Scheme) ≅ (V : Scheme) :=
    IsOpenImmersion.isoOfRangeEq
      jMap V.ι (by
        rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.range_ι]
        exact congrArg
          (fun W : (finiteAffineChowOpen g : Scheme).Opens =>
            (W : Set (finiteAffineChowOpen g)))
          hPreimage.symm)
  let eTarget :
      (finiteAffineCover (X := X)).X i ≅ (U : Scheme) :=
    ((finiteAffineCover (X := X)).f i).isoOpensRange
  refine Arrow.isoMk eSource eTarget ?_
  apply (cancel_mono U.ι).1
  calc
    eSource.hom ≫
        (finiteAffineChowToX g ∣_ U) ≫ U.ι =
      eSource.hom ≫ V.ι ≫ finiteAffineChowToX g := by
        rw [morphismRestrict_ι]
    _ = jMap ≫ finiteAffineChowToX g := by
      rw [← Category.assoc,
        IsOpenImmersion.isoOfRangeEq_hom_fac]
    _ = finiteAffineChowChartToX g i := hChart
    _ = finiteAffineChowChartToAffine g i ≫
        (finiteAffineCover (X := X)).f i := rfl
    _ = finiteAffineChowChartToAffine g i ≫
        eTarget.hom ≫ U.ι := by
          rw [Scheme.Hom.isoOpensRange_hom_ι]

instance finiteAffineChowToX_isProper :
    IsProper (finiteAffineChowToX g) := by
  apply IsZariskiLocalAtTarget.of_iSup_eq_top
    (fun i => finiteAffineTargetChartOpen (X := X) i)
    finiteAffineCover_iSup_opensRange
  intro i
  exact
    (MorphismProperty.arrow_mk_iso_iff (P := @IsProper)
      (finiteAffineChowChartRestrictIso g i)).mp
      (finiteAffineChowChartToAffine_isProper g i)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The diagonal projection is compatible with the structure morphisms. -/
lemma finiteAffineDiagonalProjection_toSpec
    (i : (finiteAffineCover (X := X)).I₀) :
    finiteAffineDiagonalProjection g i ≫
        finiteAffineChartClosureToSpec g i =
      finiteAffineDiagonalClosureToSpec g := by
  have hp :
      (Limits.Pi.π
        (fun i : (finiteAffineCover (X := X)).I₀ =>
          finiteAffineChartClosureOver g i) i).left ≫
          finiteAffineChartClosureToSpec g i =
        (finiteAffineChartClosureProductOver g).hom :=
    (Limits.Pi.π
      (fun i : (finiteAffineCover (X := X)).I₀ =>
        finiteAffineChartClosureOver g i) i).w
  unfold finiteAffineDiagonalProjection
  unfold finiteAffineDiagonalClosureToSpec
  simpa only [Category.assoc] using
    congrArg (fun k => finiteAffineDiagonalClosureι g ≫ k) hp

/-- One affine Chow chart has the same structure map whether computed through
the diagonal closure or through the target scheme. -/
lemma finiteAffineChowChart_toSpec
    (i : (finiteAffineCover (X := X)).I₀) :
    (finiteAffineChowChartOpen g i).ι ≫
        finiteAffineDiagonalClosureToSpec g =
      finiteAffineChowChartToX g i ≫ g := by
  have hproj :
      (finiteAffineChowChartOpen g i).ι ≫
          (finiteAffineDiagonalProjection g i ≫
            finiteAffineChartClosureToSpec g i) =
        (finiteAffineChowChartOpen g i).ι ≫
          finiteAffineDiagonalClosureToSpec g :=
    congrArg
      (fun k => (finiteAffineChowChartOpen g i).ι ≫ k)
      (finiteAffineDiagonalProjection_toSpec (g := g) i)
  have hchart :
      (finiteAffineChowChartToAffine g i ≫
          affineToProjectiveClosure (finiteAffineChartToSpec g i)) ≫
          finiteAffineChartClosureToSpec g i =
        ((finiteAffineChowChartOpen g i).ι ≫
          finiteAffineDiagonalProjection g i) ≫
          finiteAffineChartClosureToSpec g i :=
    congrArg
      (fun k => k ≫ finiteAffineChartClosureToSpec g i)
      (finiteAffineChowChartToAffine_toClosure g i)
  have haff :
      affineToProjectiveClosure (finiteAffineChartToSpec g i) ≫
          finiteAffineChartClosureToSpec g i =
        finiteAffineChartToSpec g i := by
    unfold finiteAffineChartClosureToSpec
    rw [← Category.assoc, Scheme.Hom.toImage_imageι,
      affineProjectiveMap_toSpec]
  calc
    (finiteAffineChowChartOpen g i).ι ≫
          finiteAffineDiagonalClosureToSpec g =
        ((finiteAffineChowChartOpen g i).ι ≫
          finiteAffineDiagonalProjection g i) ≫
          finiteAffineChartClosureToSpec g i := by
            simpa only [Category.assoc] using hproj.symm
    _ = (finiteAffineChowChartToAffine g i ≫
          affineToProjectiveClosure (finiteAffineChartToSpec g i)) ≫
          finiteAffineChartClosureToSpec g i :=
      hchart.symm
    _ = finiteAffineChowChartToAffine g i ≫
          finiteAffineChartToSpec g i := by
            rw [Category.assoc, haff]
    _ = finiteAffineChowChartToX g i ≫ g := by
            rw [finiteAffineChowChartToX, Category.assoc]

/-- The glued Chow map respects the structure morphisms to `Spec ℚ`. -/
lemma finiteAffineChowOpen_toSpec :
    (finiteAffineChowOpen g).ι ≫
        finiteAffineDiagonalClosureToSpec g =
      finiteAffineChowToX g ≫ g := by
  apply (finiteAffineChowOpenCover g).hom_ext
  intro i
  have h₀ := congrArg
    (fun k => k ≫ finiteAffineDiagonalClosureToSpec g)
    (finiteAffineChowOpenCover_ι_toClosure g i)
  have h₁ := finiteAffineChowChart_toSpec g i
  have h₂ := congrArg (fun k => k ≫ g)
    (finiteAffineChowOpenCover_ι_toX g i)
  simpa only [Category.assoc] using h₀.trans (h₁.trans h₂.symm)

instance finiteAffineDiagonalClosureToSpec_isProper :
    IsProper (finiteAffineDiagonalClosureToSpec g) := by
  unfold finiteAffineDiagonalClosureToSpec
  infer_instance

instance finiteAffineChowOpenToSpec_isProper :
    IsProper (finiteAffineChowToX g ≫ g) := inferInstance

private instance finiteAffineChowOpen_ι_isProper :
    IsProper (finiteAffineChowOpen g).ι := by
  haveI : IsProper
      ((finiteAffineChowOpen g).ι ≫
        finiteAffineDiagonalClosureToSpec g) := by
    rw [finiteAffineChowOpen_toSpec]
    infer_instance
  exact AlgebraicGeometry.IsProper.of_comp
    (finiteAffineChowOpen g).ι
    (finiteAffineDiagonalClosureToSpec g)

instance finiteAffineChowOpen_ι_isClosedImmersion :
    IsClosedImmersion (finiteAffineChowOpen g).ι :=
  (AlgebraicGeometry.IsClosedImmersion.iff_isProper_and_mono
    (f := (finiteAffineChowOpen g).ι)).2
      ⟨inferInstance, inferInstance⟩

/-- The Chow source is projective over `Spec ℚ`. -/
noncomputable def finiteAffineChowOpenFactorization :
    Submission.ProjectiveMorphisms.Factorization
      (finiteAffineChowToX g ≫ g) := by
  let F := finiteAffineDiagonalClosureFactorization g
  let i :=
    (finiteAffineChowOpen g).ι ≫
      Submission.ProjectiveMorphisms.topChartImmersion F
  haveI : IsClosedImmersion i := by
    dsimp only [i]
    infer_instance
  exact terminalFactorization
    (finiteAffineChowToX g ≫ g)
    (Submission.ProjectiveMorphisms.topChartFactorization F).dimension
    i (by
      dsimp only [i]
      rw [Category.assoc,
        Submission.ProjectiveMorphisms.topChartImmersion_fac,
        finiteAffineChowOpen_toSpec])

/-- A fixed finite affine chart used to lift the dense common open into the
Chow source. -/
noncomputable abbrev finiteAffineDistinguishedChart :
    (finiteAffineCover (X := X)).I₀ :=
  (finiteAffineCover (X := X)).idx (genericPoint X)

/-- The dense common open lifted into the glued Chow source. -/
noncomputable def finiteAffineCommonOpenToChowOpen :
    (finiteAffineCommonOpen (X := X) : Scheme) ⟶
      (finiteAffineChowOpen g : Scheme) :=
  finiteAffineCommonOpenToChowChart g
      (finiteAffineDistinguishedChart (X := X)) ≫
    (finiteAffineDiagonalClosure g).homOfLE
      (le_iSup (finiteAffineChowChartOpen g)
        (finiteAffineDistinguishedChart (X := X)))

@[reassoc]
lemma finiteAffineCommonOpenToChowOpen_ι :
    finiteAffineCommonOpenToChowOpen g ≫
        (finiteAffineChowOpen g).ι =
      (finiteAffineCommonOpenDiagonal g).toImage := by
  rw [finiteAffineCommonOpenToChowOpen, Category.assoc,
    Scheme.homOfLE_ι, finiteAffineCommonOpenToChowChart_ι]

instance finiteAffineCommonOpenToChowOpen_isOpenImmersion :
    IsOpenImmersion (finiteAffineCommonOpenToChowOpen g) := by
  haveI : IsOpenImmersion
      (finiteAffineCommonOpenToChowOpen g ≫
        (finiteAffineChowOpen g).ι) := by
    rw [finiteAffineCommonOpenToChowOpen_ι]
    infer_instance
  exact IsOpenImmersion.of_comp
    (finiteAffineCommonOpenToChowOpen g)
    (finiteAffineChowOpen g).ι

@[reassoc]
lemma finiteAffineCommonOpenToChowOpen_toX :
    finiteAffineCommonOpenToChowOpen g ≫
        finiteAffineChowToX g =
      (finiteAffineCommonOpen (X := X) : X.Opens).ι := by
  rw [finiteAffineCommonOpenToChowOpen, Category.assoc]
  let i := finiteAffineDistinguishedChart (X := X)
  let jMap :
      (finiteAffineChowChartOpen g i : Scheme) ⟶
        (finiteAffineChowOpen g : Scheme) :=
    (finiteAffineDiagonalClosure g).homOfLE
      (le_iSup (finiteAffineChowChartOpen g) i)
  have hCover : (finiteAffineChowOpenCover g).f i = jMap := rfl
  have hChart :
      jMap ≫ finiteAffineChowToX g =
        finiteAffineChowChartToX g i := by
    rw [← hCover]
    exact finiteAffineChowOpenCover_ι_toX g i
  rw [hChart, finiteAffineCommonOpenToChowChart_toX]

private noncomputable instance finiteAffineCommonOpen_nonempty :
    Nonempty (finiteAffineCommonOpen (X := X) : Scheme) :=
  ⟨⟨genericPoint X,
    genericPoint_mem_finiteAffineCommonOpen (X := X)⟩⟩

private instance finiteAffineCommonOpen_isIntegral :
    IsIntegral (finiteAffineCommonOpen (X := X) : Scheme) :=
  isIntegral_of_isOpenImmersion
    (finiteAffineCommonOpen (X := X) : X.Opens).ι

private noncomputable instance finiteAffineChowOpen_nonempty :
    Nonempty (finiteAffineChowOpen g : Scheme) :=
  Nonempty.map (finiteAffineCommonOpenToChowOpen g)
    finiteAffineCommonOpen_nonempty

private instance finiteAffineChowOpen_isIntegral :
    IsIntegral (finiteAffineChowOpen g : Scheme) :=
  isIntegral_of_isOpenImmersion (finiteAffineChowOpen g).ι

/-- The inverse image of the common dense open in the Chow source. -/
noncomputable abbrev finiteAffineChowDensePreimage :
    (finiteAffineChowOpen g : Scheme).Opens :=
  finiteAffineChowToX g ⁻¹ᵁ finiteAffineCommonOpen (X := X)

/-- The common dense open lifted into its inverse image in the Chow source. -/
noncomputable def finiteAffineCommonOpenToDensePreimage :
    (finiteAffineCommonOpen (X := X) : Scheme) ⟶
      (finiteAffineChowDensePreimage g : Scheme) :=
  IsOpenImmersion.lift (finiteAffineChowDensePreimage g).ι
    (finiteAffineCommonOpenToChowOpen g) (by
      rintro _ ⟨x, rfl⟩
      refine ⟨⟨finiteAffineCommonOpenToChowOpen g x, ?_⟩, rfl⟩
      change finiteAffineChowToX g
          (finiteAffineCommonOpenToChowOpen g x) ∈
        finiteAffineCommonOpen (X := X)
      rw [← Scheme.Hom.comp_apply,
        finiteAffineCommonOpenToChowOpen_toX]
      exact x.2)

@[reassoc]
lemma finiteAffineCommonOpenToDensePreimage_ι :
    finiteAffineCommonOpenToDensePreimage g ≫
        (finiteAffineChowDensePreimage g).ι =
      finiteAffineCommonOpenToChowOpen g :=
  IsOpenImmersion.lift_fac _ _ _

@[reassoc]
lemma finiteAffineCommonOpenToDensePreimage_section :
    finiteAffineCommonOpenToDensePreimage g ≫
        (finiteAffineChowToX g ∣_
          finiteAffineCommonOpen (X := X)) =
      𝟙 _ := by
  rw [← cancel_mono (finiteAffineCommonOpen (X := X) : X.Opens).ι]
  rw [Category.assoc, morphismRestrict_ι,
    ← Category.assoc, finiteAffineCommonOpenToDensePreimage_ι,
    finiteAffineCommonOpenToChowOpen_toX]
  simp

private noncomputable instance finiteAffineChowDensePreimage_nonempty :
    Nonempty (finiteAffineChowDensePreimage g : Scheme) :=
  Nonempty.map (finiteAffineCommonOpenToDensePreimage g)
    finiteAffineCommonOpen_nonempty

private instance finiteAffineChowDensePreimage_isIntegral :
    IsIntegral (finiteAffineChowDensePreimage g : Scheme) :=
  isIntegral_of_isOpenImmersion (finiteAffineChowDensePreimage g).ι

instance finiteAffineCommonOpenToDensePreimage_isOpenImmersion :
    IsOpenImmersion (finiteAffineCommonOpenToDensePreimage g) := by
  haveI : IsOpenImmersion
      (finiteAffineCommonOpenToDensePreimage g ≫
        (finiteAffineChowDensePreimage g).ι) := by
    rw [finiteAffineCommonOpenToDensePreimage_ι]
    infer_instance
  exact IsOpenImmersion.of_comp
    (finiteAffineCommonOpenToDensePreimage g)
    (finiteAffineChowDensePreimage g).ι

instance finiteAffineCommonOpenToDensePreimage_isClosedImmersion :
    IsClosedImmersion (finiteAffineCommonOpenToDensePreimage g) := by
  haveI : IsClosedImmersion
      (finiteAffineCommonOpenToDensePreimage g ≫
        (finiteAffineChowToX g ∣_
          finiteAffineCommonOpen (X := X))) := by
    rw [finiteAffineCommonOpenToDensePreimage_section]
    infer_instance
  exact IsClosedImmersion.of_comp
    (finiteAffineCommonOpenToDensePreimage g)
    (finiteAffineChowToX g ∣_
      finiteAffineCommonOpen (X := X))

instance finiteAffineCommonOpenToDensePreimage_surjective :
    Surjective (finiteAffineCommonOpenToDensePreimage g) := by
  let s := finiteAffineCommonOpenToDensePreimage g
  have hs : IsClopen (Set.range s) :=
    ⟨s.isClosedEmbedding.isClosed_range,
      s.isOpenEmbedding.isOpen_range⟩
  have hne : (Set.range s).Nonempty := Set.range_nonempty s
  exact ⟨Set.range_eq_univ.mp (hs.eq_univ hne)⟩

instance finiteAffineCommonOpenToDensePreimage_isIso :
    IsIso (finiteAffineCommonOpenToDensePreimage g) :=
  (isIso_iff_isOpenImmersion_and_surjective _).2
    ⟨inferInstance, inferInstance⟩

/-- The Chow modification is unchanged over the common dense open. -/
noncomputable def finiteAffineChowDenseIso :
    (finiteAffineChowDensePreimage g : Scheme) ≅
      (finiteAffineCommonOpen (X := X) : Scheme) :=
  (asIso (finiteAffineCommonOpenToDensePreimage g)).symm

lemma finiteAffineChowDenseIso_hom :
    (finiteAffineChowDenseIso g).hom =
      finiteAffineChowToX g ∣_
        finiteAffineCommonOpen (X := X) := by
  rw [← cancel_epi (finiteAffineCommonOpenToDensePreimage g)]
  change finiteAffineCommonOpenToDensePreimage g ≫
      inv (finiteAffineCommonOpenToDensePreimage g) =
    finiteAffineCommonOpenToDensePreimage g ≫
      (finiteAffineChowToX g ∣_
        finiteAffineCommonOpen (X := X))
  exact (IsIso.hom_inv_id
    (finiteAffineCommonOpenToDensePreimage g)).trans
      (finiteAffineCommonOpenToDensePreimage_section g).symm

private noncomputable instance
    finiteAffineCommonOpenToChowOpen_isDominant :
    IsDominant (finiteAffineCommonOpenToChowOpen g) := by
  haveI : IsDominant
      (finiteAffineCommonOpenToChowOpen g ≫
        (finiteAffineChowOpen g).ι) := by
    rw [finiteAffineCommonOpenToChowOpen_ι]
    infer_instance
  exact IsDominant.of_comp_of_isOpenImmersion
    (finiteAffineCommonOpenToChowOpen g)
    (finiteAffineChowOpen g).ι

instance finiteAffineChowToX_isDominant :
    IsDominant (finiteAffineChowToX g) := by
  haveI : IsDominant
      (finiteAffineCommonOpenToChowOpen g ≫
        finiteAffineChowToX g) := by
    rw [finiteAffineCommonOpenToChowOpen_toX]
    constructor
    change Dense
      (Set.range (finiteAffineCommonOpen (X := X) : X.Opens).ι)
    rw [Scheme.Opens.range_ι]
    exact dense_finiteAffineCommonOpen (X := X)
  exact IsDominant.of_comp
    (finiteAffineCommonOpenToChowOpen g)
    (finiteAffineChowToX g)

instance finiteAffineChowToX_surjective :
    Surjective (finiteAffineChowToX g) := inferInstance

/-- The finite-affine-cover construction assembled as the absolute Chow envelope
used in the support dévissage. -/
noncomputable def finiteAffineEnvelope :
    Envelope g where
  source := finiteAffineChowOpen g
  modification := finiteAffineChowToX g
  isProper := inferInstance
  isSurjective := inferInstance
  denseOpen := finiteAffineCommonOpen (X := X)
  dense_denseOpen := dense_finiteAffineCommonOpen (X := X)
  denseIso := finiteAffineChowDenseIso g
  denseIso_hom := finiteAffineChowDenseIso_hom g
  sourceFactorization := finiteAffineChowOpenFactorization g

/-- Chow's lemma over `Spec ℚ`, in the absolute form required by the final
cohomology argument. -/
theorem existsEnvelope :
    Nonempty (Envelope g) :=
  ⟨finiteAffineEnvelope g⟩

end Proper

end

end Submission.Chow
