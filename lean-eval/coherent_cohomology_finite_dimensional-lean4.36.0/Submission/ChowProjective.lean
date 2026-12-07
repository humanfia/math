import Submission.Chow

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Submission.Chow

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

attribute [local instance] Classical.propDecidable
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {X : Scheme.{0}} [IsIntegral X]
variable (g : X ⟶ Spec (CommRingCat.of ℚ)) [LocallyOfFiniteType g]

noncomputable def denseAffineProjectiveRingHom :
    MvPolynomial (Fin (denseAffineDimension g + 1)) ℚ →+*
      Γ(X, (denseAffineOpen (X := X) : X.Opens)) :=
  MvPolynomial.eval₂Hom (denseAffineAlgebraMap g)
    (Fin.cases 1 fun i =>
      denseAffinePresentationMap g (MvPolynomial.X i))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma denseAffineProjectiveRingHom_surjective :
    Function.Surjective (denseAffineProjectiveRingHom g) := by
  letI := denseAffineAlgebra g
  let v : Fin (denseAffineDimension g + 1) →
      Γ(X, (denseAffineOpen (X := X) : X.Opens)) :=
    Fin.cases 1 fun i =>
      denseAffinePresentationMap g (MvPolynomial.X i)
  have hhom :
      MvPolynomial.eval₂Hom (denseAffineAlgebraMap g)
          (v ∘ Fin.succ) =
        (denseAffinePresentationMap g).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [MvPolynomial.eval₂Hom_C]
      have h := (denseAffinePresentationMap g).commutes r
      change denseAffinePresentationMap g (MvPolynomial.C r) =
        denseAffineAlgebraMap g r at h
      exact h.symm
    · intro i
      simp [v]
  intro b
  obtain ⟨p, hp⟩ := denseAffinePresentationMap_surjective g b
  refine ⟨MvPolynomial.rename Fin.succ p, ?_⟩
  change MvPolynomial.eval₂Hom (denseAffineAlgebraMap g) v
      (MvPolynomial.rename Fin.succ p) = b
  rw [MvPolynomial.eval₂Hom_rename, hhom]
  exact hp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma denseAffineProjectiveRingHom_rename
    (p : MvPolynomial (Fin (denseAffineDimension g)) ℚ) :
    denseAffineProjectiveRingHom g (MvPolynomial.rename Fin.succ p) =
      denseAffinePresentationMap g p := by
  letI := denseAffineAlgebra g
  rw [denseAffineProjectiveRingHom, MvPolynomial.eval₂Hom_rename]
  have hhom :
      MvPolynomial.eval₂Hom (denseAffineAlgebraMap g)
          ((Fin.cases 1 fun i =>
            denseAffinePresentationMap g (MvPolynomial.X i)) ∘ Fin.succ) =
        (denseAffinePresentationMap g).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [MvPolynomial.eval₂Hom_C]
      have h := (denseAffinePresentationMap g).commutes r
      change denseAffinePresentationMap g (MvPolynomial.C r) =
        denseAffineAlgebraMap g r at h
      exact h.symm
    · intro i
      simp
  rw [hhom]
  simp

lemma denseAffineProjectiveRingHom_coordinate_zero :
    denseAffineProjectiveRingHom g
        (Submission.ProjectiveSpace.coordinate ℚ
          (denseAffineDimension g) 0) = 1 := by
  simp [denseAffineProjectiveRingHom, Submission.ProjectiveSpace.coordinate]

lemma denseAffineProjectiveRingHom_irrelevant :
    (HomogeneousIdeal.irrelevant
      (Submission.ProjectiveSpace.homogeneousPieces ℚ
        (denseAffineDimension g))).toIdeal.map
        (denseAffineProjectiveRingHom g) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  rw [← denseAffineProjectiveRingHom_coordinate_zero g]
  apply Ideal.mem_map_of_mem
  exact HomogeneousIdeal.mem_irrelevant_of_mem
    (Submission.ProjectiveSpace.homogeneousPieces ℚ
      (denseAffineDimension g))
    zero_lt_one
    (Submission.ProjectiveSpace.coordinate_mem ℚ
      (denseAffineDimension g) 0)

noncomputable def denseAffineProjectiveTopRingHom :
    MvPolynomial (Fin (denseAffineDimension g + 1)) ℚ →+*
      Γ((denseAffineOpen (X := X) : Scheme), ⊤) :=
  (denseAffineOpen (X := X) : X.Opens).topIso.inv.hom.comp
    (denseAffineProjectiveRingHom g)

lemma denseAffineProjectiveTopRingHom_surjective :
    Function.Surjective (denseAffineProjectiveTopRingHom g) :=
  (ConcreteCategory.bijective_of_isIso
    (denseAffineOpen (X := X) : X.Opens).topIso.inv).2.comp
      (denseAffineProjectiveRingHom_surjective g)

lemma denseAffineProjectiveTopRingHom_coordinate_zero :
    denseAffineProjectiveTopRingHom g
        (Submission.ProjectiveSpace.coordinate ℚ
          (denseAffineDimension g) 0) = 1 := by
  rw [denseAffineProjectiveTopRingHom, RingHom.comp_apply,
    denseAffineProjectiveRingHom_coordinate_zero]
  exact map_one _

lemma denseAffineProjectiveTopRingHom_irrelevant :
    (HomogeneousIdeal.irrelevant
      (Submission.ProjectiveSpace.homogeneousPieces ℚ
        (denseAffineDimension g))).toIdeal.map
        (denseAffineProjectiveTopRingHom g) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  rw [← denseAffineProjectiveTopRingHom_coordinate_zero g]
  apply Ideal.mem_map_of_mem
  exact HomogeneousIdeal.mem_irrelevant_of_mem
    (Submission.ProjectiveSpace.homogeneousPieces ℚ
      (denseAffineDimension g))
    zero_lt_one
    (Submission.ProjectiveSpace.coordinate_mem ℚ
      (denseAffineDimension g) 0)

noncomputable def denseAffineProjectiveMap :
    (denseAffineOpen (X := X) : Scheme) ⟶
      Submission.ProjectiveSpace.scheme ℚ (denseAffineDimension g) :=
  Proj.fromOfGlobalSections
    (Submission.ProjectiveSpace.homogeneousPieces ℚ
      (denseAffineDimension g))
    (denseAffineProjectiveTopRingHom g)
    (denseAffineProjectiveTopRingHom_irrelevant g)

lemma denseAffineProjectiveMap_preimage_standardOpen :
    denseAffineProjectiveMap g ⁻¹ᵁ
        Submission.ProjectiveSpace.standardOpen ℚ
          (denseAffineDimension g) 0 = ⊤ := by
  rw [denseAffineProjectiveMap, Submission.ProjectiveSpace.standardOpen,
    Proj.fromOfGlobalSections_preimage_basicOpen _ _ _
      zero_lt_one
      (Submission.ProjectiveSpace.coordinate_mem ℚ
        (denseAffineDimension g) 0)]
  rw [denseAffineProjectiveTopRingHom_coordinate_zero]
  simp

noncomputable def denseAffineProjectiveAwayMonomial
    (e : Fin (denseAffineDimension g) →₀ ℕ) (c : ℚ) :
    HomogeneousLocalization.Away
      (Submission.ProjectiveSpace.homogeneousPieces ℚ
        (denseAffineDimension g))
      (Submission.ProjectiveSpace.coordinate ℚ
        (denseAffineDimension g) 0) :=
  HomogeneousLocalization.Away.mk
    (Submission.ProjectiveSpace.homogeneousPieces ℚ
      (denseAffineDimension g))
    (Submission.ProjectiveSpace.coordinate_mem ℚ
      (denseAffineDimension g) 0)
    e.degree
    (MvPolynomial.monomial
      (e.embDomain ⟨Fin.succ, Fin.succ_injective _⟩) c)
    (MvPolynomial.isHomogeneous_monomial c (by
      rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
      let emb : Fin (denseAffineDimension g) ↪
          Fin (denseAffineDimension g + 1) :=
        ⟨Fin.succ, Fin.succ_injective _⟩
      have h := @Finsupp.sum_embDomain
        (Fin (denseAffineDimension g))
        (Fin (denseAffineDimension g + 1))
        ℕ ℕ _ _ e emb (fun _ n => n)
      rw [Finsupp.sum_fintype _ (fun _ n => n) (by simp),
        Finsupp.sum_fintype _ (fun _ n => n) (by simp)] at h
      simpa using h))

noncomputable def denseAffineProjectiveAwayPreimage
    (p : MvPolynomial (Fin (denseAffineDimension g)) ℚ) :
    HomogeneousLocalization.Away
      (Submission.ProjectiveSpace.homogeneousPieces ℚ
        (denseAffineDimension g))
      (Submission.ProjectiveSpace.coordinate ℚ
        (denseAffineDimension g) 0) :=
  Finsupp.sum (AddMonoidAlgebra.coeff p) fun e c =>
    denseAffineProjectiveAwayMonomial g e c

noncomputable def denseAffineTopPresentationRingHom :
    MvPolynomial (Fin (denseAffineDimension g)) ℚ →+*
      Γ((denseAffineOpen (X := X) : Scheme), ⊤) :=
  (denseAffineProjectiveTopRingHom g).comp
    (MvPolynomial.rename Fin.succ).toRingHom

lemma denseAffineTopPresentationRingHom_surjective :
    Function.Surjective (denseAffineTopPresentationRingHom g) := by
  intro b
  obtain ⟨b', hb'⟩ :=
    (ConcreteCategory.bijective_of_isIso
      (denseAffineOpen (X := X) : X.Opens).topIso.inv).2 b
  obtain ⟨p, hp⟩ := denseAffinePresentationMap_surjective g b'
  refine ⟨p, ?_⟩
  rw [denseAffineTopPresentationRingHom, RingHom.comp_apply,
    denseAffineProjectiveTopRingHom, RingHom.comp_apply]
  change (denseAffineOpen (X := X) : X.Opens).topIso.inv.hom
      (denseAffineProjectiveRingHom g (MvPolynomial.rename Fin.succ p)) = b
  rw [denseAffineProjectiveRingHom_rename]
  rw [hp, hb']

noncomputable def denseAffineProjectiveLocalizedMap :
    HomogeneousLocalization.Away
        (Submission.ProjectiveSpace.homogeneousPieces ℚ
          (denseAffineDimension g))
        (Submission.ProjectiveSpace.coordinate ℚ
          (denseAffineDimension g) 0) →+*
      Localization.Away
        (denseAffineProjectiveTopRingHom g
          (Submission.ProjectiveSpace.coordinate ℚ
            (denseAffineDimension g) 0)) :=
  (IsLocalization.map
    (M := Submonoid.powers
      (Submission.ProjectiveSpace.coordinate ℚ
        (denseAffineDimension g) 0))
    (T := Submonoid.powers
      (denseAffineProjectiveTopRingHom g
        (Submission.ProjectiveSpace.coordinate ℚ
          (denseAffineDimension g) 0)))
    (Localization.Away
      (denseAffineProjectiveTopRingHom g
        (Submission.ProjectiveSpace.coordinate ℚ
          (denseAffineDimension g) 0)))
    (denseAffineProjectiveTopRingHom g) (by
      apply Submonoid.powers_le.mpr
      exact Submonoid.mem_powers _)).comp
    (algebraMap
      (HomogeneousLocalization.Away
        (Submission.ProjectiveSpace.homogeneousPieces ℚ
          (denseAffineDimension g))
        (Submission.ProjectiveSpace.coordinate ℚ
          (denseAffineDimension g) 0))
      (Localization.Away
        (Submission.ProjectiveSpace.coordinate ℚ
          (denseAffineDimension g) 0)))

lemma denseAffineProjectiveTopRingHom_rename (p :
    MvPolynomial (Fin (denseAffineDimension g)) ℚ) :
    denseAffineProjectiveTopRingHom g (MvPolynomial.rename Fin.succ p) =
      denseAffineTopPresentationRingHom g p := by
  rfl

lemma denseAffineProjectiveLocalizedMap_monomial
    (e : Fin (denseAffineDimension g) →₀ ℕ) (c : ℚ) :
    denseAffineProjectiveLocalizedMap g
        (denseAffineProjectiveAwayMonomial g e c) =
      algebraMap
        Γ((denseAffineOpen (X := X) : Scheme), ⊤)
        (Localization.Away
          (denseAffineProjectiveTopRingHom g
            (Submission.ProjectiveSpace.coordinate ℚ
              (denseAffineDimension g) 0)))
        (denseAffineTopPresentationRingHom g
          (MvPolynomial.monomial e c)) := by
  rw [denseAffineProjectiveLocalizedMap,
    denseAffineProjectiveAwayMonomial,
    RingHom.comp_apply,
    HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk,
    Localization.mk_eq_mk'_apply,
    IsLocalization.map_mk']
  rw [Finsupp.embDomain_eq_mapDomain]
  rw [← MvPolynomial.rename_monomial]
  have hnum :
      denseAffineProjectiveTopRingHom g
          (MvPolynomial.rename
            (⇑(⟨Fin.succ, Fin.succ_injective _⟩ :
              Fin (denseAffineDimension g) ↪
                Fin (denseAffineDimension g + 1)))
            (MvPolynomial.monomial e c)) =
        denseAffineTopPresentationRingHom g
          (MvPolynomial.monomial e c) := by
    change denseAffineProjectiveTopRingHom g
        (MvPolynomial.rename Fin.succ (MvPolynomial.monomial e c)) =
      denseAffineTopPresentationRingHom g (MvPolynomial.monomial e c)
    exact denseAffineProjectiveTopRingHom_rename g _
  rw [hnum, IsLocalization.mk'_eq_iff_eq_mul]
  change _ = _ * algebraMap _ _
    (denseAffineProjectiveTopRingHom g
      ((Submission.ProjectiveSpace.coordinate ℚ
        (denseAffineDimension g) 0) ^ e.degree))
  rw [map_pow, denseAffineProjectiveTopRingHom_coordinate_zero]
  simp

set_option backward.isDefEq.respectTransparency true in
lemma denseAffineProjectiveLocalizedMap_preimage
    (p : MvPolynomial (Fin (denseAffineDimension g)) ℚ) :
    denseAffineProjectiveLocalizedMap g
        (denseAffineProjectiveAwayPreimage g p) =
      algebraMap
        Γ((denseAffineOpen (X := X) : Scheme), ⊤)
        (Localization.Away
          (denseAffineProjectiveTopRingHom g
            (Submission.ProjectiveSpace.coordinate ℚ
              (denseAffineDimension g) 0)))
        (denseAffineTopPresentationRingHom g p) := by
  rw [denseAffineProjectiveAwayPreimage,
    MvPolynomial.sum_def]
  conv_rhs => rw [MvPolynomial.as_sum p]
  rw [map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro e he
  exact denseAffineProjectiveLocalizedMap_monomial g e
    (p.coeff e)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
instance denseAffineProjectiveMap_isImmersion :
    IsImmersion (denseAffineProjectiveMap g) := by
  let N := denseAffineDimension g
  let 𝒜 := Submission.ProjectiveSpace.homogeneousPieces ℚ N
  let t := Submission.ProjectiveSpace.coordinate ℚ N 0
  let B := Γ((denseAffineOpen (X := X) : Scheme), ⊤)
  let q := denseAffineProjectiveTopRingHom g
  let Q := Localization.Away (q t)
  let localizedMap : HomogeneousLocalization.Away 𝒜 t →+* Q :=
    denseAffineProjectiveLocalizedMap g
  have hlocalized : Function.Surjective localizedMap := by
    intro z
    obtain ⟨b, rfl⟩ :=
      IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem
        (q t) (by rw [denseAffineProjectiveTopRingHom_coordinate_zero]; exact
          IsIdempotentElem.one)
        z
    obtain ⟨p, hp⟩ := denseAffineTopPresentationRingHom_surjective g b
    refine ⟨denseAffineProjectiveAwayPreimage g p, ?_⟩
    change denseAffineProjectiveLocalizedMap g
        (denseAffineProjectiveAwayPreimage g p) =
      algebraMap B Q b
    rw [denseAffineProjectiveLocalizedMap_preimage, hp]
  haveI : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom localizedMap)) :=
    IsClosedImmersion.spec_of_surjective _ hlocalized
  let chartLocalizedMap : HomogeneousLocalization.Away 𝒜 t →+* Q :=
    (IsLocalization.map
      (M := Submonoid.powers t)
      (T := Submonoid.powers (q t))
      Q q (by
        rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers])).comp
      (algebraMap
        (HomogeneousLocalization.Away 𝒜 t)
        (Localization.Away t))
  have hChartLocalized :
      Function.Surjective chartLocalizedMap := by
    change Function.Surjective (denseAffineProjectiveLocalizedMap g)
    exact hlocalized
  haveI : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom chartLocalizedMap)) :=
    IsClosedImmersion.spec_of_surjective _ hChartLocalized
  let localMap :=
    Proj.toBasicOpenOfGlobalSections 𝒜 q
      (show q t = q t from rfl) zero_lt_one
      (Submission.ProjectiveSpace.coordinate_mem ℚ N 0)
  haveI : IsClosedImmersion localMap := by
    have hlocalMap :
        localMap =
          ((denseAffineOpen (X := X) : Scheme).isoOfEq
              ((denseAffineOpen (X := X) : Scheme).toSpecΓ_preimage_basicOpen
                (q t))).inv ≫
            ((denseAffineOpen (X := X) : Scheme).toSpecΓ ∣_
              PrimeSpectrum.basicOpen (q t)) ≫
            (basicOpenIsoSpecAway (q t)).hom ≫
            Spec.map (CommRingCat.ofHom chartLocalizedMap) ≫
            (Proj.basicOpenIsoSpec 𝒜 t
              (Submission.ProjectiveSpace.coordinate_mem ℚ N 0)
              zero_lt_one).inv := by
      rfl
    rw [hlocalMap]
    infer_instance
  let restricted :=
    (denseAffineProjectiveMap g) ∣_
      Submission.ProjectiveSpace.standardOpen ℚ N 0
  haveI : IsClosedImmersion restricted := by
    have hrestricted :
        restricted =
          (Scheme.isoOfEq _
              (Proj.fromOfGlobalSections_preimage_basicOpen
                𝒜 q (denseAffineProjectiveTopRingHom_irrelevant g)
                zero_lt_one
                (Submission.ProjectiveSpace.coordinate_mem ℚ N 0))).hom ≫
            localMap := by
      dsimp [restricted, denseAffineProjectiveMap, localMap, 𝒜, q, t]
      exact Proj.fromOfGlobalSections_morphismRestrict
        _ _ _ zero_lt_one
          (Submission.ProjectiveSpace.coordinate_mem ℚ N 0)
    rw [hrestricted]
    exact MorphismProperty.RespectsIso.precomp
      (P := @IsClosedImmersion)
      (Scheme.isoOfEq _
        (Proj.fromOfGlobalSections_preimage_basicOpen
          𝒜 q (denseAffineProjectiveTopRingHom_irrelevant g)
          zero_lt_one
          (Submission.ProjectiveSpace.coordinate_mem ℚ N 0))).hom
      localMap inferInstance
  have htop :
      denseAffineProjectiveMap g ⁻¹ᵁ
          Submission.ProjectiveSpace.standardOpen ℚ N 0 = ⊤ :=
    denseAffineProjectiveMap_preimage_standardOpen g
  have hfac :
      denseAffineProjectiveMap g =
        (denseAffineOpen (X := X) : Scheme).topIso.inv ≫
          ((denseAffineOpen (X := X) : Scheme).isoOfEq htop).inv ≫
          restricted ≫
          (Submission.ProjectiveSpace.standardOpen ℚ N 0).ι := by
    simp [restricted]
  rw [hfac]
  infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma denseAffineProjectiveMap_toSpec :
    denseAffineProjectiveMap g ≫
        Submission.ProjectiveSpace.toSpec ℚ (denseAffineDimension g) =
      (denseAffineOpen (X := X) : X.Opens).ι ≫ g := by
  rw [denseAffineProjectiveMap, Submission.ProjectiveSpace.toSpec,
    ← Category.assoc,
    Proj.fromOfGlobalSections_toSpecZero]
  rw [Category.assoc, ← Spec.map_comp]
  let V := denseAffineOpen (X := X)
  let e := Submission.ProjectiveSpace.degreeZeroRingEquiv ℚ
    (denseAffineDimension g)
  have hRing :
      e.toCommRingCatIso.hom ≫
          CommRingCat.ofHom
            ((denseAffineProjectiveTopRingHom g).comp
              (algebraMap
                (Submission.ProjectiveSpace.homogeneousPieces ℚ
                  (denseAffineDimension g) 0)
                (MvPolynomial (Fin (denseAffineDimension g + 1)) ℚ))) =
        CommRingCat.ofHom
          (V.1.topIso.inv.hom.comp (denseAffineAlgebraMap g)) := by
    ext r
    change denseAffineProjectiveTopRingHom g
        (MvPolynomial.C r) =
      V.1.topIso.inv.hom (denseAffineAlgebraMap g r)
    simp [denseAffineProjectiveTopRingHom,
      denseAffineProjectiveRingHom]
    rfl
  rw [hRing]
  rw [show CommRingCat.ofHom
      (V.1.topIso.inv.hom.comp (denseAffineAlgebraMap g)) =
        CommRingCat.ofHom (denseAffineAlgebraMap g) ≫
          V.1.topIso.inv by rfl]
  rw [Spec.map_comp]
  change V.1.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (denseAffineAlgebraMap g)) =
    V.1.ι ≫ g
  let U : (Spec (CommRingCat.of ℚ)).Opens := ⊤
  have hMap : CommRingCat.ofHom (denseAffineAlgebraMap g) =
      (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫
        g.appLE U V.1 (by simp [U]) := by
    rfl
  rw [hMap, Spec.map_comp]
  have hTop :
      (isAffineOpen_top (Spec (CommRingCat.of ℚ))).fromSpec =
        Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv := by
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  rw [← hTop]
  have hAff := IsAffineOpen.SpecMap_appLE_fromSpec g
    (isAffineOpen_top (Spec (CommRingCat.of ℚ))) V.2 (by simp)
  rw [hAff]
  rw [← Category.assoc, V.2.toSpecΓ_fromSpec]

open Submission.ProjectiveMorphisms

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def terminalChartFactorization
    {U : Scheme.{0}} (f : U ⟶ Spec (CommRingCat.of ℚ)) (N : ℕ)
    (i : U ⟶ Submission.ProjectiveSpace.scheme ℚ N)
    [IsClosedImmersion i]
    (hi : i ≫ Submission.ProjectiveSpace.toSpec ℚ N = f) :
    ChartFactorization f
      ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of ℚ))⟩ := by
  let hpre : f ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of ℚ)).Opens) = ⊤ := by simp
  let sourceIso :
      (f ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of ℚ)).Opens) : Scheme) ≅ U :=
    U.isoOfEq hpre ≪≫ U.topIso
  let e := (Scheme.ΓSpecIso (CommRingCat.of ℚ)).commRingCatIsoToRingEquiv
  let targetIso := projectiveSpaceIso N e.symm
  refine
    { dimension := N
      immersion := sourceIso.hom ≫ i ≫ targetIso.hom
      isClosedImmersion := ?_
      fac := ?_ }
  · haveI : IsIso sourceIso.hom := inferInstance
    haveI : IsIso targetIso.hom := inferInstance
    rw [MorphismProperty.cancel_left_of_respectsIso
      (P := @IsClosedImmersion) sourceIso.hom]
    rw [MorphismProperty.cancel_right_of_respectsIso
      (P := @IsClosedImmersion) _ targetIso.hom]
    infer_instance
  · apply (cancel_mono
      (⊤ : (Spec (CommRingCat.of ℚ)).Opens).ι).1
    change sourceIso.hom ≫ i ≫ targetIso.hom ≫
        Submission.ProjectiveSpace.toSpec
          Γ(Spec (CommRingCat.of ℚ),
            (⊤ : (Spec (CommRingCat.of ℚ)).Opens)) N ≫
        (isAffineOpen_top (Spec (CommRingCat.of ℚ))).isoSpec.inv ≫
        (⊤ : (Spec (CommRingCat.of ℚ)).Opens).ι =
      (f ∣_ (⊤ : (Spec (CommRingCat.of ℚ)).Opens)) ≫
        (⊤ : (Spec (CommRingCat.of ℚ)).Opens).ι
    let πQ := Submission.ProjectiveSpace.toSpec ℚ N
    let πΓ := Submission.ProjectiveSpace.toSpec
      Γ(Spec (CommRingCat.of ℚ),
        (⊤ : (Spec (CommRingCat.of ℚ)).Opens)) N
    let σ := Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℚ)).hom
    have hP : targetIso.hom ≫ πΓ = πQ ≫ σ := by
      exact projectiveSpaceMap_toSpec N e.toRingHom
    have hTop :
        (isAffineOpen_top (Spec (CommRingCat.of ℚ))).fromSpec =
          Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv := by
      rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
    have hσ : σ ≫
        (isAffineOpen_top (Spec (CommRingCat.of ℚ))).fromSpec = 𝟙 _ := by
      rw [hTop, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
    have hR := morphismRestrict_ι f
      (⊤ : (Spec (CommRingCat.of ℚ)).Opens)
    calc
      sourceIso.hom ≫ i ≫ targetIso.hom ≫ πΓ ≫
          (isAffineOpen_top (Spec (CommRingCat.of ℚ))).isoSpec.inv ≫
          (⊤ : (Spec (CommRingCat.of ℚ)).Opens).ι =
        sourceIso.hom ≫ i ≫ targetIso.hom ≫ πΓ ≫
          (isAffineOpen_top (Spec (CommRingCat.of ℚ))).fromSpec := by
            simpa only [Category.assoc] using congrArg
              (fun k => sourceIso.hom ≫ i ≫ targetIso.hom ≫ πΓ ≫ k)
              (IsAffineOpen.isoSpec_inv_ι
                (isAffineOpen_top (Spec (CommRingCat.of ℚ))))
      _ = sourceIso.hom ≫ i ≫ πQ ≫ σ ≫
          (isAffineOpen_top (Spec (CommRingCat.of ℚ))).fromSpec := by
            simpa only [Category.assoc] using congrArg
              (fun k => sourceIso.hom ≫ i ≫ k ≫
                (isAffineOpen_top (Spec (CommRingCat.of ℚ))).fromSpec) hP
      _ = sourceIso.hom ≫ i ≫ πQ := by
        simp only [hσ, Category.comp_id]
      _ = sourceIso.hom ≫ f := by
        simpa only [Category.assoc] using congrArg
          (fun k => sourceIso.hom ≫ k) hi
      _ = (f ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of ℚ)).Opens)).ι ≫ f := by
        congr 1
        simp [sourceIso]
      _ = (f ∣_ (⊤ : (Spec (CommRingCat.of ℚ)).Opens)) ≫
          (⊤ : (Spec (CommRingCat.of ℚ)).Opens).ι := hR.symm

noncomputable def terminalFactorization
    {U : Scheme.{0}} (f : U ⟶ Spec (CommRingCat.of ℚ)) (N : ℕ)
    (i : U ⟶ Submission.ProjectiveSpace.scheme ℚ N)
    [IsClosedImmersion i]
    (hi : i ≫ Submission.ProjectiveSpace.toSpec ℚ N = f) :
    Factorization f where
  ι := PUnit
  fintype := inferInstance
  chart := fun _ =>
    ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of ℚ))⟩
  covers := by simp
  factorization := fun _ =>
    terminalChartFactorization f N i hi

noncomputable def denseQuasiProjective :
    DenseQuasiProjective g := by
  let V := denseAffineOpen (X := X)
  let i := denseAffineProjectiveMap g
  refine
    { open_ := V
      dense_open := dense_denseAffineOpen
      target :=
        Submission.ProjectiveSpace.scheme ℚ (denseAffineDimension g)
      projection :=
        Submission.ProjectiveSpace.toSpec ℚ (denseAffineDimension g)
      projectionProper := inferInstance
      projectionFactorization :=
        terminalFactorization
          (Submission.ProjectiveSpace.toSpec ℚ (denseAffineDimension g))
          (denseAffineDimension g)
          (𝟙 _)
          (Category.id_comp _)
      immersion := i
      immersionImmersion := ?_
      comm := ?_ }
  · dsimp only [i]
    infer_instance
  · dsimp only [V, i]
    exact (denseAffineProjectiveMap_toSpec g).symm

theorem exists_denseQuasiProjective :
    Nonempty (DenseQuasiProjective g) :=
  ⟨denseQuasiProjective g⟩

end

section Affine

variable {X : Scheme.{0}} [IsIntegral X] [IsAffine X]
variable (g : X ⟶ Spec (CommRingCat.of ℚ)) [LocallyOfFiniteType g]

/-- The canonical identification of an affine scheme with the chosen dense
affine chart, which is `⊤` in the affine case. -/
noncomputable def affineDenseOpenIso :
    X ≅ (denseAffineOpen (X := X) : Scheme) :=
  X.topIso.symm ≪≫
    X.isoOfEq (denseAffineOpen_eq_top (X := X)).symm

/-- An affine finite-type integral `ℚ`-scheme immersed into projective space. -/
noncomputable def affineProjectiveMap :
    X ⟶ Submission.ProjectiveSpace.scheme ℚ (denseAffineDimension g) :=
  (affineDenseOpenIso (X := X)).hom ≫ denseAffineProjectiveMap g

instance affineProjectiveMap_isImmersion :
    IsImmersion (affineProjectiveMap g) := by
  dsimp only [affineProjectiveMap]
  infer_instance

@[reassoc]
lemma affineProjectiveMap_toSpec :
    affineProjectiveMap g ≫
        Submission.ProjectiveSpace.toSpec ℚ (denseAffineDimension g) =
      g := by
  rw [affineProjectiveMap, Category.assoc,
    denseAffineProjectiveMap_toSpec]
  rw [← Category.assoc]
  change (X.topIso.symm ≪≫
      X.isoOfEq (denseAffineOpen_eq_top (X := X)).symm).hom ≫
        (denseAffineOpen (X := X) : X.Opens).ι ≫ g = g
  simp

/-- The projective closure of an affine chart. -/
noncomputable abbrev affineProjectiveClosure : Scheme.{0} :=
  (affineProjectiveMap g).image

/-- The dense affine chart inside its projective closure. -/
noncomputable abbrev affineToProjectiveClosure :
    X ⟶ affineProjectiveClosure g :=
  (affineProjectiveMap g).toImage

/-- The closed immersion of the affine chart closure into projective space. -/
noncomputable abbrev affineProjectiveClosureι :
    affineProjectiveClosure g ⟶
      Submission.ProjectiveSpace.scheme ℚ (denseAffineDimension g) :=
  (affineProjectiveMap g).imageι

instance affineProjectiveClosureι_isClosedImmersion :
    IsClosedImmersion (affineProjectiveClosureι g) := inferInstance

end Affine

end Submission.Chow
