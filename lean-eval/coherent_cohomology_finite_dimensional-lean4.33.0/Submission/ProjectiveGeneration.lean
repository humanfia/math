import Submission.ProjectiveCoherence

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits

namespace Submission.ProjectiveSpace

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

attribute [local instance] Classical.propDecidable
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R] (N : ℕ)

noncomputable abbrev standardChartRing (j : Fin (N + 1)) :=
  HomogeneousLocalization.Away (homogeneousPieces R N) (coordinate R N j)

noncomputable def standardOpenIsoSpec (j : Fin (N + 1)) :
    (standardOpen R N j).toScheme ≅
      Spec (.of (standardChartRing R N j)) :=
  Proj.basicOpenIsoSpec (homogeneousPieces R N)
    (coordinate R N j) (coordinate_mem R N j) zero_lt_one

noncomputable def standardCoordinateRatio (i j : Fin (N + 1)) :
    standardChartRing R N j :=
  HomogeneousLocalization.Away.mk (homogeneousPieces R N)
    (coordinate_mem R N j) 1 (coordinate R N i) (coordinate_mem R N i)

lemma awayι_preimage_standardOpen (i j : Fin (N + 1)) :
    (Proj.awayι (homogeneousPieces R N) (coordinate R N j)
        (coordinate_mem R N j) zero_lt_one) ⁻¹ᵁ standardOpen R N i =
      PrimeSpectrum.basicOpen (standardCoordinateRatio R N i j) := by
  simpa [standardOpen, standardCoordinateRatio,
    HomogeneousLocalization.Away.isLocalizationElem] using
    (Proj.awayι_preimage_basicOpen (homogeneousPieces R N)
      (coordinate_mem R N j) zero_lt_one (coordinate_mem R N i) zero_lt_one)

noncomputable def standardChartMap (j : Fin (N + 1)) :
    Spec (.of (standardChartRing R N j)) ⟶ scheme R N :=
  Proj.awayι (homogeneousPieces R N) (coordinate R N j)
    (coordinate_mem R N j) zero_lt_one

noncomputable instance standardChartMap_isOpenImmersion
    (j : Fin (N + 1)) : IsOpenImmersion (standardChartMap R N j) := by
  dsimp [standardChartMap]
  infer_instance

lemma standardChartMap_opensRange (j : Fin (N + 1)) :
    (standardChartMap R N j).opensRange = standardOpen R N j := by
  exact Proj.opensRange_awayι (homogeneousPieces R N)
    (coordinate R N j) (coordinate_mem R N j) zero_lt_one

lemma standardChartMap_image_top (j : Fin (N + 1)) :
    standardChartMap R N j ''ᵁ (⊤ : (Spec (.of (standardChartRing R N j))).Opens) =
      standardOpen R N j := by
  rw [Scheme.Hom.image_top_eq_opensRange, standardChartMap_opensRange]

lemma standardChartMap_image_overlap (i j : Fin (N + 1)) :
    standardChartMap R N j ''ᵁ
        PrimeSpectrum.basicOpen (standardCoordinateRatio R N i j) =
      standardOpen R N j ⊓ standardOpen R N i := by
  rw [← awayι_preimage_standardOpen R N i j]
  change standardChartMap R N j ''ᵁ
      standardChartMap R N j ⁻¹ᵁ standardOpen R N i = _
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
  rw [standardChartMap_opensRange]

lemma standardChartMap_preimage_triple (i k j : Fin (N + 1)) :
    standardChartMap R N j ⁻¹ᵁ
        (standardOpen R N i ⊓ standardOpen R N k) =
      PrimeSpectrum.basicOpen
        (standardCoordinateRatio R N i j * standardCoordinateRatio R N k j) := by
  rw [PrimeSpectrum.basicOpen_mul, ← awayι_preimage_standardOpen R N i j,
    ← awayι_preimage_standardOpen R N k j]
  rfl

lemma standardChartMap_image_triple (i k j : Fin (N + 1)) :
    standardChartMap R N j ''ᵁ PrimeSpectrum.basicOpen
        (standardCoordinateRatio R N i j * standardCoordinateRatio R N k j) =
      (standardOpen R N j ⊓ standardOpen R N k) ⊓ standardOpen R N i := by
  rw [← standardChartMap_preimage_triple R N i k j]
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
  rw [standardChartMap_opensRange]
  ac_rfl

noncomputable def standardChartTopSectionsIso
    (M : (scheme R N).Modules) (j : Fin (N + 1)) :
    Γ(M.restrict (standardChartMap R N j), ⊤) ≅
      Γ(M, standardOpen R N j) :=
  M.restrictAppIso (standardChartMap R N j) ⊤ ≪≫
    M.presheaf.mapIso (eqToIso (standardChartMap_image_top R N j).symm).op

noncomputable def standardChartOverlapSectionsIso
    (M : (scheme R N).Modules) (i j : Fin (N + 1)) :
    Γ(M.restrict (standardChartMap R N j),
        PrimeSpectrum.basicOpen (standardCoordinateRatio R N i j)) ≅
      Γ(M, standardOpen R N j ⊓ standardOpen R N i) :=
    M.restrictAppIso (standardChartMap R N j)
      (PrimeSpectrum.basicOpen (standardCoordinateRatio R N i j)) ≪≫
    M.presheaf.mapIso (eqToIso
      (standardChartMap_image_overlap R N i j).symm).op

noncomputable def standardChartTripleSectionsIso
    (M : (scheme R N).Modules) (i k j : Fin (N + 1)) :
    Γ(M.restrict (standardChartMap R N j),
        PrimeSpectrum.basicOpen
          (standardCoordinateRatio R N i j * standardCoordinateRatio R N k j)) ≅
      Γ(M, (standardOpen R N j ⊓ standardOpen R N k) ⊓ standardOpen R N i) :=
    M.restrictAppIso (standardChartMap R N j)
      (PrimeSpectrum.basicOpen
        (standardCoordinateRatio R N i j * standardCoordinateRatio R N k j)) ≪≫
    M.presheaf.mapIso (eqToIso
      (standardChartMap_image_triple R N i k j).symm).op

noncomputable def standardChartTopRingIso (j : Fin (N + 1)) :
    Γ(Spec (.of (standardChartRing R N j)), ⊤) ≅
      Γ(scheme R N, standardOpen R N j) :=
  ((standardChartMap R N j).appIso ⊤).symm ≪≫
    (scheme R N).presheaf.mapIso
      (eqToIso (standardChartMap_image_top R N j).symm).op

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma standardChartTopRingIso_hom (j : Fin (N + 1)) :
    (standardChartTopRingIso R N j).hom =
      (Proj.basicOpenIsoSpec (homogeneousPieces R N)
        (coordinate R N j) (coordinate_mem R N j) zero_lt_one).hom.appTop ≫
        (standardOpen R N j).topIso.hom := by
  let e := Proj.basicOpenIsoSpec (homogeneousPieces R N)
    (coordinate R N j) (coordinate_mem R N j) zero_lt_one
  have he := IsOpenImmersion.app_eq_appIso_inv_app_of_comp_eq
    e.hom e.inv (𝟙 _) e.hom_inv_id.symm
      (⊤ : (Spec (.of (standardChartRing R N j))).Opens)
  change _ = e.hom.app (⊤ : (Spec (.of (standardChartRing R N j))).Opens) ≫
    (standardOpen R N j).topIso.hom
  rw [he]
  dsimp [standardChartTopRingIso, standardChartMap]
  simp only [standardOpen, Proj.awayι, Scheme.Hom.comp_appIso,
    Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv, eqToIso.inv, Category.assoc]
  rw [cancel_epi (e.inv.appIso ⊤).inv]
  rw [← Functor.map_comp]
  congr 1
  simp only [Scheme.Opens.ι_appIso, Iso.refl_inv]
  congr 1

lemma ΓSpec_inv_comp_standardChartTopRingIso_hom (j : Fin (N + 1)) :
    (Scheme.ΓSpecIso (.of (standardChartRing R N j))).inv ≫
        (standardChartTopRingIso R N j).hom =
      Proj.awayToSection (homogeneousPieces R N) (coordinate R N j) := by
  rw [standardChartTopRingIso_hom]
  rw [Proj.basicOpenIsoSpec_hom]
  have h := Proj.basicOpenToSpec_app_top (homogeneousPieces R N) (coordinate R N j)
  change (Proj.basicOpenToSpec (homogeneousPieces R N) (coordinate R N j)).appTop = _ at h
  rw [h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  change Proj.awayToSection (homogeneousPieces R N) (coordinate R N j) ≫
      (standardOpen R N j).topIso.inv ≫ (standardOpen R N j).topIso.hom = _
  change (Proj.basicOpenIsoAway (homogeneousPieces R N)
      (coordinate R N j) (coordinate_mem R N j) zero_lt_one).hom ≫
        (standardOpen R N j).topIso.inv ≫ (standardOpen R N j).topIso.hom =
      (Proj.basicOpenIsoAway (homogeneousPieces R N)
        (coordinate R N j) (coordinate_mem R N j) zero_lt_one).hom
  rw [Iso.inv_hom_id, Category.comp_id]

noncomputable def standardChartOverlapRingIso (i j : Fin (N + 1)) :
    Γ(Spec (.of (standardChartRing R N j)),
        PrimeSpectrum.basicOpen (standardCoordinateRatio R N i j)) ≅
      Γ(scheme R N, standardOpen R N j ⊓ standardOpen R N i) :=
  ((standardChartMap R N j).appIso
    (PrimeSpectrum.basicOpen (standardCoordinateRatio R N i j))).symm ≪≫
      (scheme R N).presheaf.mapIso (eqToIso
        (standardChartMap_image_overlap R N i j).symm).op

noncomputable def standardChartScalarSection
    (j : Fin (N + 1)) (a : standardChartRing R N j) :
    Γ(scheme R N, standardOpen R N j) :=
  (standardChartTopRingIso R N j).hom
    ((Scheme.ΓSpecIso (.of (standardChartRing R N j))).inv a)

lemma standardChartScalarSection_eq_awayToSection
    (j : Fin (N + 1)) (a : standardChartRing R N j) :
    standardChartScalarSection R N j a =
      (Proj.awayToSection (homogeneousPieces R N) (coordinate R N j)).hom a := by
  have h := ConcreteCategory.congr_hom
    (ΓSpec_inv_comp_standardChartTopRingIso_hom R N j) a
  simpa [standardChartScalarSection, ConcreteCategory.comp_apply] using h

noncomputable def standardCoordinateRatioSection (i j : Fin (N + 1)) :
    Γ(scheme R N, standardOpen R N j) :=
  standardChartScalarSection R N j (standardCoordinateRatio R N i j)

@[simp]
lemma standardCoordinateRatio_self (i : Fin (N + 1)) :
    standardCoordinateRatio R N i i = 1 := by
  apply HomogeneousLocalization.val_injective
  simp [standardCoordinateRatio, HomogeneousLocalization.Away.val_mk]

@[simp]
lemma standardCoordinateRatioSection_self (i : Fin (N + 1)) :
    standardCoordinateRatioSection R N i i = 1 := by
  rw [standardCoordinateRatioSection, standardCoordinateRatio_self]
  simp [standardChartScalarSection]

noncomputable def standardCoordinateRatioOverlapSection
    (i k j : Fin (N + 1)) :
    Γ(scheme R N, standardOpen R N j ⊓ standardOpen R N k) :=
  (scheme R N).presheaf.map (homOfLE (show
    standardOpen R N j ⊓ standardOpen R N k ≤ standardOpen R N j
      from inf_le_left)).op (standardCoordinateRatioSection R N i j)

lemma exists_extension_pow_of_isQuasicoherent
    {A : CommRingCat} (M : (Spec A).Modules) [M.IsQuasicoherent]
    (f : A) (s : Γ(M, PrimeSpectrum.basicOpen f)) :
    ∃ (n : ℕ) (t : Γ(M, ⊤)),
      M.presheaf.map (homOfLE le_top).op t = f ^ n • s := by
  have hlocalizing :
      AlgebraicGeometry.IsLocalizing
        (AlgebraicGeometry.modulesSpecToSheaf.obj M) :=
    (AlgebraicGeometry.isIso_fromTildeΓ_iff_isLocalizing M).mp
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M)
  let φ (g : A) :=
    ((AlgebraicGeometry.modulesSpecToSheaf.obj M).obj.map
      (PrimeSpectrum.basicOpen g).leTop.op).hom
  have hf (g : A) : IsLocalizedModule.Away g (φ g) := hlocalizing g
  obtain ⟨n, t, ht⟩ := (hf f).surj _ _ s
  exact ⟨n, t, ht.symm⟩

lemma exists_pow_smul_eq_zero_of_restrict_eq_zero
    {A : CommRingCat} (M : (Spec A).Modules) [M.IsQuasicoherent]
    (f : A) (t : Γ(M, ⊤))
    (ht : M.presheaf.map (homOfLE le_top).op t =
      (0 : Γ(M, PrimeSpectrum.basicOpen f))) :
    ∃ n : ℕ, f ^ n • t = 0 := by
  have hlocalizing :
      AlgebraicGeometry.IsLocalizing
        (AlgebraicGeometry.modulesSpecToSheaf.obj M) :=
    (AlgebraicGeometry.isIso_fromTildeΓ_iff_isLocalizing M).mp
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M)
  let φ (g : A) :=
    ((AlgebraicGeometry.modulesSpecToSheaf.obj M).obj.map
      (PrimeSpectrum.basicOpen g).leTop.op).hom
  have hf (g : A) : IsLocalizedModule.Away g (φ g) := hlocalizing g
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    (IsLocalizedModule.eq_zero_iff (.powers f) (φ f)).mp ht
  exact ⟨n, hn⟩

lemma exists_pow_smul_eq_zero_on_basicOpen
    {A : CommRingCat} (M : (Spec A).Modules) [M.IsQuasicoherent]
    (f g : A) (hfg : PrimeSpectrum.basicOpen f ≤ PrimeSpectrum.basicOpen g)
    (t : Γ(M, PrimeSpectrum.basicOpen g))
    (ht : M.presheaf.map (homOfLE hfg).op t =
      (0 : Γ(M, PrimeSpectrum.basicOpen f))) :
    ∃ n : ℕ, f ^ n • t = 0 := by
  obtain ⟨n, t', ht'⟩ := exists_extension_pow_of_isQuasicoherent M g t
  have htTop : M.presheaf.map (homOfLE (show
      PrimeSpectrum.basicOpen f ≤ (⊤ : (Spec A).Opens) from le_top)).op t' =
      (0 : Γ(M, PrimeSpectrum.basicOpen f)) := by
    calc
      _ = M.presheaf.map (homOfLE hfg).op
          (M.presheaf.map (homOfLE (show
            PrimeSpectrum.basicOpen g ≤ (⊤ : (Spec A).Opens) from le_top)).op t') := by
        rw [← Functor.map_comp_apply]
        congr 2
      _ = M.presheaf.map (homOfLE hfg).op (g ^ n • t) := by erw [ht']
      _ = 0 := by
        erw [M.map_smul_Spec, ht]
        change g ^ n • (0 : Γ(M, PrimeSpectrum.basicOpen f)) = 0
        exact smul_zero _
  obtain ⟨m, hm⟩ :=
    exists_pow_smul_eq_zero_of_restrict_eq_zero M f t' htTop
  refine ⟨m, ((M.isSMulRegular_of_le_basicOpen le_rfl).pow n).right_eq_zero_of_smul ?_⟩
  simp [smul_comm, ← ht', ← M.map_smul_Spec, hm]

lemma exists_pow_smul_eq_zero_on_basicOpen_inf
    {A : CommRingCat} (M : (Spec A).Modules) [M.IsQuasicoherent]
    (f g : A) (t : Γ(M, PrimeSpectrum.basicOpen g))
    (ht : M.presheaf.map
      (homOfLE (PrimeSpectrum.basicOpen_mul_le_right f g)).op t =
        (0 : Γ(M, PrimeSpectrum.basicOpen (f * g)))) :
    ∃ n : ℕ, f ^ n • t = 0 := by
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_on_basicOpen M (f * g) g
    (PrimeSpectrum.basicOpen_mul_le_right f g) t ht
  refine ⟨n, ((M.isSMulRegular_of_le_basicOpen le_rfl).pow n).right_eq_zero_of_smul ?_⟩
  simpa [← mul_smul, ← mul_pow, ← mul_comm f] using hn

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma standardChartSectionsIso_map
    (M : (scheme R N).Modules) (i j : Fin (N + 1))
    (t : Γ(M.restrict (standardChartMap R N j), ⊤)) :
    (standardChartOverlapSectionsIso R N M i j).hom
        ((M.restrict (standardChartMap R N j)).presheaf.map
          (homOfLE le_top).op t) =
      M.presheaf.map (homOfLE (show
        standardOpen R N j ⊓ standardOpen R N i ≤ standardOpen R N j
          from inf_le_left)).op
        ((standardChartTopSectionsIso R N M j).hom t) := by
  dsimp [standardChartOverlapSectionsIso, standardChartTopSectionsIso]
  simp only [eqToHom_op, Scheme.Modules.map_restrictAppIso_hom_apply]
  simp [← Functor.map_comp_apply, eqToHom_comp_homOfLE_op,
    homOfLE_op_comp_eqToHom]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma standardChartTripleSectionsIso_map
    (M : (scheme R N).Modules) (i k j : Fin (N + 1))
    (t : Γ(M.restrict (standardChartMap R N j),
      PrimeSpectrum.basicOpen (standardCoordinateRatio R N k j))) :
    (standardChartTripleSectionsIso R N M i k j).hom
        ((M.restrict (standardChartMap R N j)).presheaf.map
          (homOfLE (PrimeSpectrum.basicOpen_mul_le_right
            (standardCoordinateRatio R N i j)
            (standardCoordinateRatio R N k j))).op t) =
      M.presheaf.map (homOfLE (show
        (standardOpen R N j ⊓ standardOpen R N k) ⊓ standardOpen R N i ≤
          standardOpen R N j ⊓ standardOpen R N k from inf_le_left)).op
        ((standardChartOverlapSectionsIso R N M k j).hom t) := by
  dsimp [standardChartTripleSectionsIso, standardChartOverlapSectionsIso]
  erw [Scheme.Modules.map_restrictAppIso_hom_apply]
  simp only [eqToHom_op]
  simp [← Functor.map_comp_apply, eqToHom_comp_homOfLE_op]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma standardChartRingIso_map
    (i j : Fin (N + 1))
    (r : Γ(Spec (.of (standardChartRing R N j)), ⊤)) :
    (standardChartOverlapRingIso R N i j).hom
        ((Spec (.of (standardChartRing R N j))).presheaf.map
          (homOfLE le_top).op r) =
      (scheme R N).presheaf.map (homOfLE (show
        standardOpen R N j ⊓ standardOpen R N i ≤ standardOpen R N j
          from inf_le_left)).op
        ((standardChartTopRingIso R N j).hom r) := by
  dsimp [standardChartOverlapRingIso, standardChartTopRingIso]
  simp only [eqToHom_op]
  let k := ((homOfLE le_top).op :
    Opposite.op (⊤ : (Spec (.of (standardChartRing R N j))).Opens) ⟶
      Opposite.op (PrimeSpectrum.basicOpen
        (standardCoordinateRatio R N i j)))
  have hnat :
      ((standardChartMap R N j).appIso
        (PrimeSpectrum.basicOpen
          (standardCoordinateRatio R N i j))).inv
          ((Spec (.of (standardChartRing R N j))).presheaf.map k r) =
        (scheme R N).presheaf.map
          ((standardChartMap R N j).opensFunctor.op.map k)
            (((standardChartMap R N j).appIso ⊤).inv r) :=
    ConcreteCategory.congr_hom
      (Scheme.Hom.appIso_inv_naturality (standardChartMap R N j) k) r
  rw [hnat]
  simp [k, ← Functor.map_comp_apply, eqToHom_comp_homOfLE_op,
    homOfLE_op_comp_eqToHom]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma standardChartOverlapSectionsIso_smul
    (M : (scheme R N).Modules) (i j : Fin (N + 1))
    (r : Γ(Spec (.of (standardChartRing R N j)),
      PrimeSpectrum.basicOpen (standardCoordinateRatio R N i j)))
    (s : Γ(M.restrict (Proj.awayι (homogeneousPieces R N)
        (coordinate R N j) (coordinate_mem R N j) zero_lt_one),
      PrimeSpectrum.basicOpen (standardCoordinateRatio R N i j))) :
    (standardChartOverlapSectionsIso R N M i j).hom
        ((r • s) : Γ(M.restrict (Proj.awayι (homogeneousPieces R N)
            (coordinate R N j) (coordinate_mem R N j) zero_lt_one),
          PrimeSpectrum.basicOpen (standardCoordinateRatio R N i j))) =
      (standardChartOverlapRingIso R N i j).hom r •
        (standardChartOverlapSectionsIso R N M i j).hom s := by
  dsimp [standardChartOverlapSectionsIso, standardChartOverlapRingIso]
  simp only [eqToHom_op]
  rw [Scheme.Modules.smul_restrictAppIso_hom_apply]
  erw [M.map_smul]
  congr 1

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma exists_standardChart_extension
    (M : (scheme R N).Modules) [M.IsQuasicoherent]
    (i j : Fin (N + 1))
    (s : Γ(M, standardOpen R N j ⊓ standardOpen R N i)) :
    ∃ (n : ℕ) (t : Γ(M, standardOpen R N j)),
      M.presheaf.map (homOfLE (show
          standardOpen R N j ⊓ standardOpen R N i ≤ standardOpen R N j
        from inf_le_left)).op t =
        ((scheme R N).presheaf.map (homOfLE (show
            standardOpen R N j ⊓ standardOpen R N i ≤ standardOpen R N j
          from inf_le_left)).op
          (standardCoordinateRatioSection R N i j)) ^ n • s := by
  let f := standardChartMap R N j
  let a := standardCoordinateRatio R N i j
  let M' := M.restrict f
  let eTop := standardChartTopSectionsIso R N M j
  let eOverlap := standardChartOverlapSectionsIso R N M i j
  let s' : Γ(M', PrimeSpectrum.basicOpen a) := eOverlap.inv s
  obtain ⟨n, t, ht⟩ :=
    exists_extension_pow_of_isQuasicoherent M' a s'
  refine ⟨n, eTop.hom t, ?_⟩
  rw [← standardChartSectionsIso_map R N M i j t]
  rw [ht]
  rw [Scheme.Modules.smul_Spec_def]
  rw [standardChartOverlapSectionsIso_smul]
  dsimp [a]
  change (standardChartOverlapRingIso R N i j).hom
      ((Spec (.of (standardChartRing R N j))).presheaf.map
        (homOfLE le_top).op
        ((Scheme.ΓSpecIso (.of (standardChartRing R N j))).inv
          (standardCoordinateRatio R N i j ^ n))) •
      eOverlap.hom s' = _
  rw [standardChartRingIso_map]
  simp [s', eOverlap, standardCoordinateRatioSection,
    standardChartScalarSection]

structure StandardChartExtension
    (M : (scheme R N).Modules) (i : Fin (N + 1))
    (s : Γ(M, standardOpen R N i)) where
  exponent : ℕ
  sections (j : Fin (N + 1)) : Γ(M, standardOpen R N j)
  restrict_eq (j : Fin (N + 1)) :
    M.presheaf.map (homOfLE (show
        standardOpen R N j ⊓ standardOpen R N i ≤ standardOpen R N j
          from inf_le_left)).op (sections j) =
      (standardCoordinateRatioOverlapSection R N i i j) ^ exponent •
        M.presheaf.map (homOfLE (show
          standardOpen R N j ⊓ standardOpen R N i ≤ standardOpen R N i
            from inf_le_right)).op s

lemma exists_standardChartExtension
    (M : (scheme R N).Modules) [M.IsQuasicoherent]
    (i : Fin (N + 1)) (s : Γ(M, standardOpen R N i)) :
    Nonempty (StandardChartExtension R N M i s) := by
  have hEach (j : Fin (N + 1)) :
      ∃ (n : ℕ) (t : Γ(M, standardOpen R N j)),
        M.presheaf.map (homOfLE (show
            standardOpen R N j ⊓ standardOpen R N i ≤ standardOpen R N j
              from inf_le_left)).op t =
          (standardCoordinateRatioOverlapSection R N i i j) ^ n •
            M.presheaf.map (homOfLE (show
              standardOpen R N j ⊓ standardOpen R N i ≤ standardOpen R N i
                from inf_le_right)).op s := by
    simpa [standardCoordinateRatioOverlapSection] using
      exists_standardChart_extension R N M i j
        (M.presheaf.map (homOfLE (show
          standardOpen R N j ⊓ standardOpen R N i ≤ standardOpen R N i
            from inf_le_right)).op s)
  choose n t ht using hEach
  let D := ⨆ j, n j
  have hnD (j : Fin (N + 1)) : n j ≤ D :=
    le_ciSup (Finite.bddAbove_range n) j
  let u (j : Fin (N + 1)) : Γ(M, standardOpen R N j) :=
    (standardCoordinateRatioSection R N i j) ^ (D - n j) • t j
  refine ⟨⟨D, u, fun j ↦ ?_⟩⟩
  dsimp [u]
  erw [M.map_smul]
  rw [map_pow, ht j, ← mul_smul]
  change ((standardCoordinateRatioOverlapSection R N i i j) ^ (D - n j) *
      (standardCoordinateRatioOverlapSection R N i i j) ^ n j) •
        M.presheaf.map (homOfLE (show
          standardOpen R N j ⊓ standardOpen R N i ≤ standardOpen R N i
            from inf_le_right)).op s =
      (standardCoordinateRatioOverlapSection R N i i j) ^ D •
        M.presheaf.map (homOfLE (show
          standardOpen R N j ⊓ standardOpen R N i ≤ standardOpen R N i
            from inf_le_right)).op s
  rw [← pow_add, Nat.sub_add_cancel (hnD j)]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma exists_pow_smul_eq_zero_on_standardChart_overlap
    (M : (scheme R N).Modules) [M.IsQuasicoherent]
    (i k j : Fin (N + 1))
    (t : Γ(M, standardOpen R N j ⊓ standardOpen R N k))
    (ht : M.presheaf.map (homOfLE (show
        (standardOpen R N j ⊓ standardOpen R N k) ⊓ standardOpen R N i ≤
          standardOpen R N j ⊓ standardOpen R N k from inf_le_left)).op t = 0) :
    ∃ n : ℕ, (standardCoordinateRatioOverlapSection R N i k j) ^ n • t = 0 := by
  let f := standardCoordinateRatio R N i j
  let g := standardCoordinateRatio R N k j
  let M' := M.restrict (standardChartMap R N j)
  let eOverlap := standardChartOverlapSectionsIso R N M k j
  let eTriple := standardChartTripleSectionsIso R N M i k j
  let t' : Γ(M', PrimeSpectrum.basicOpen g) := eOverlap.inv t
  have ht' : M'.presheaf.map
      (homOfLE (PrimeSpectrum.basicOpen_mul_le_right f g)).op t' = 0 := by
    let y := M'.presheaf.map
      (homOfLE (PrimeSpectrum.basicOpen_mul_le_right f g)).op t'
    have hy : eTriple.hom y = 0 := by
      dsimp [y]
      rw [standardChartTripleSectionsIso_map R N M i k j t']
      dsimp [t', eOverlap]
      erw [Iso.inv_hom_id_apply, ht]
    calc
      _ = (ConcreteCategory.hom eTriple.inv) (eTriple.hom y) :=
        (Iso.hom_inv_id_apply eTriple y).symm
      _ = (ConcreteCategory.hom eTriple.inv) 0 := by rw [hy]
      _ = 0 := map_zero (ConcreteCategory.hom eTriple.inv)
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_on_basicOpen_inf M' f g t' ht'
  refine ⟨n, ?_⟩
  have hn' := congrArg eOverlap.hom hn
  rw [map_zero] at hn'
  rw [Scheme.Modules.smul_Spec_def] at hn'
  rw [standardChartOverlapSectionsIso_smul R N M k j] at hn'
  dsimp [f, g] at hn'
  erw [standardChartRingIso_map R N k j] at hn'
  have hr : (standardChartTopRingIso R N j).hom
      ((Scheme.ΓSpecIso (.of (standardChartRing R N j))).inv
        (standardCoordinateRatio R N i j ^ n)) =
      (standardCoordinateRatioSection R N i j) ^ n := by
    change (standardChartTopRingIso R N j).hom
        ((Scheme.ΓSpecIso (.of (standardChartRing R N j))).inv
          (standardCoordinateRatio R N i j ^ n)) =
      ((standardChartTopRingIso R N j).hom
        ((Scheme.ΓSpecIso (.of (standardChartRing R N j))).inv
          (standardCoordinateRatio R N i j))) ^ n
    rw [map_pow, map_pow]
  have ht'' : eOverlap.hom t' = t := by
    dsimp [t']
    exact Iso.inv_hom_id_apply eOverlap t
  rw [hr, ht'', map_pow] at hn'
  exact hn'

set_option maxHeartbeats 1000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma standardCoordinateRatioSection_cocycle (i k j : Fin (N + 1)) :
    (scheme R N).presheaf.map (homOfLE (show
        standardOpen R N j ⊓ standardOpen R N k ≤ standardOpen R N j
          from inf_le_left)).op
        (standardCoordinateRatioSection R N i j) =
      (scheme R N).presheaf.map (homOfLE (show
          standardOpen R N j ⊓ standardOpen R N k ≤ standardOpen R N j
            from inf_le_left)).op
          (standardCoordinateRatioSection R N k j) *
        (scheme R N).presheaf.map (homOfLE (show
          standardOpen R N j ⊓ standardOpen R N k ≤ standardOpen R N k
            from inf_le_right)).op
          (standardCoordinateRatioSection R N i k) := by
  simp only [standardCoordinateRatioSection,
    standardChartScalarSection_eq_awayToSection]
  apply Proj.ext
  funext p
  rcases p with ⟨x, hx⟩
  change ProjectiveSpectrum (homogeneousPieces R N) at x
  let xj : ProjectiveSpectrum.basicOpen
      (homogeneousPieces R N) (coordinate R N j) := ⟨x, hx.1⟩
  let xk : ProjectiveSpectrum.basicOpen
      (homogeneousPieces R N) (coordinate R N k) := ⟨x, hx.2⟩
  change ((ProjectiveSpectrum.Proj.awayToSection
        (homogeneousPieces R N) (coordinate R N j))
        (standardCoordinateRatio R N i j)).1 xj =
    ((ProjectiveSpectrum.Proj.awayToSection
        (homogeneousPieces R N) (coordinate R N j))
        (standardCoordinateRatio R N k j)).1 xj *
      ((ProjectiveSpectrum.Proj.awayToSection
          (homogeneousPieces R N) (coordinate R N k))
        (standardCoordinateRatio R N i k)).1 xk
  apply HomogeneousLocalization.val_injective
    x.asHomogeneousIdeal.toIdeal.primeCompl
  rw [HomogeneousLocalization.val_mul]
  change (HomogeneousLocalization.mapId (homogeneousPieces R N)
      (Submonoid.powers_le.mpr xj.2)
      (standardCoordinateRatio R N i j)).val =
    (HomogeneousLocalization.mapId (homogeneousPieces R N)
      (Submonoid.powers_le.mpr xj.2)
      (standardCoordinateRatio R N k j)).val *
    (HomogeneousLocalization.mapId (homogeneousPieces R N)
      (Submonoid.powers_le.mpr xk.2)
      (standardCoordinateRatio R N i k)).val
  simp only [HomogeneousLocalization.mapId, standardCoordinateRatio,
    HomogeneousLocalization.Away.mk, HomogeneousLocalization.map_mk,
    HomogeneousLocalization.val_mk, Localization.mk_mul,
    GradedRingHom.id_apply, pow_one]
  apply Localization.mk_eq_mk_iff.mpr
  rw [Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_one, one_mul, Submonoid.coe_mul]
  ring
noncomputable def StandardChartExtension.discrepancy
    {M : (scheme R N).Modules} {i : Fin (N + 1)}
    {s : Γ(M, standardOpen R N i)}
    (E : StandardChartExtension R N M i s) (j k : Fin (N + 1)) :
    Γ(M, standardOpen R N j ⊓ standardOpen R N k) :=
  M.presheaf.map (homOfLE inf_le_left).op (E.sections j) -
    (standardCoordinateRatioOverlapSection R N k k j) ^ E.exponent •
      M.presheaf.map (homOfLE inf_le_right).op (E.sections k)

set_option maxHeartbeats 1000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma StandardChartExtension.discrepancy_restrict
    {M : (scheme R N).Modules} [M.IsQuasicoherent]
    {i : Fin (N + 1)} {s : Γ(M, standardOpen R N i)}
    (E : StandardChartExtension R N M i s) (j k : Fin (N + 1)) :
    M.presheaf.map (homOfLE (show
        (standardOpen R N j ⊓ standardOpen R N k) ⊓ standardOpen R N i ≤
          standardOpen R N j ⊓ standardOpen R N k from inf_le_left)).op
        (E.discrepancy R N j k) = 0 := by
  let T := (standardOpen R N j ⊓ standardOpen R N k) ⊓ standardOpen R N i
  have hj := congrArg (fun z => M.presheaf.map (homOfLE (show
      T ≤ standardOpen R N j ⊓ standardOpen R N i from
        le_inf (le_trans inf_le_left inf_le_left) inf_le_right)).op z)
    (E.restrict_eq j)
  have hk := congrArg (fun z => M.presheaf.map (homOfLE (show
      T ≤ standardOpen R N k ⊓ standardOpen R N i from
        le_inf (le_trans inf_le_left inf_le_right) inf_le_right)).op z)
    (E.restrict_eq k)
  erw [M.map_smul] at hj hk
  have hj' :
      M.presheaf.map (homOfLE (show T ≤
          standardOpen R N j ⊓ standardOpen R N k from inf_le_left)).op
          (M.presheaf.map (homOfLE (show
            standardOpen R N j ⊓ standardOpen R N k ≤ standardOpen R N j
              from inf_le_left)).op (E.sections j)) =
        ((scheme R N).presheaf.map (homOfLE (show
          T ≤ standardOpen R N j ⊓ standardOpen R N i from
            le_inf (le_trans inf_le_left inf_le_left) inf_le_right)).op
          (standardCoordinateRatioOverlapSection R N i i j ^ E.exponent)) •
        M.presheaf.map (homOfLE (show
          T ≤ standardOpen R N j ⊓ standardOpen R N i from
            le_inf (le_trans inf_le_left inf_le_left) inf_le_right)).op
          (M.presheaf.map (homOfLE (show
            standardOpen R N j ⊓ standardOpen R N i ≤ standardOpen R N i
              from inf_le_right)).op s) := by
    calc
      _ = M.presheaf.map (homOfLE (show
            T ≤ standardOpen R N j ⊓ standardOpen R N i from
              le_inf (le_trans inf_le_left inf_le_left) inf_le_right)).op
          (M.presheaf.map (homOfLE (show
            standardOpen R N j ⊓ standardOpen R N i ≤ standardOpen R N j
              from inf_le_left)).op (E.sections j)) := by
        simp only [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]
        congr 2
      _ = _ := hj
  have hk' :
      M.presheaf.map (homOfLE (show T ≤
          standardOpen R N j ⊓ standardOpen R N k from inf_le_left)).op
          (M.presheaf.map (homOfLE (show
            standardOpen R N j ⊓ standardOpen R N k ≤ standardOpen R N k
              from inf_le_right)).op (E.sections k)) =
        ((scheme R N).presheaf.map (homOfLE (show
          T ≤ standardOpen R N k ⊓ standardOpen R N i from
            le_inf (le_trans inf_le_left inf_le_right) inf_le_right)).op
          (standardCoordinateRatioOverlapSection R N i i k ^ E.exponent)) •
        M.presheaf.map (homOfLE (show
          T ≤ standardOpen R N k ⊓ standardOpen R N i from
            le_inf (le_trans inf_le_left inf_le_right) inf_le_right)).op
          (M.presheaf.map (homOfLE (show
            standardOpen R N k ⊓ standardOpen R N i ≤ standardOpen R N i
              from inf_le_right)).op s) := by
    calc
      _ = M.presheaf.map (homOfLE (show
            T ≤ standardOpen R N k ⊓ standardOpen R N i from
              le_inf (le_trans inf_le_left inf_le_right) inf_le_right)).op
          (M.presheaf.map (homOfLE (show
            standardOpen R N k ⊓ standardOpen R N i ≤ standardOpen R N k
              from inf_le_left)).op (E.sections k)) := by
        simp only [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]
        congr 2
      _ = _ := hk
  dsimp [StandardChartExtension.discrepancy]
  rw [map_sub, M.map_smul]
  rw [hj', hk']
  have hratio :
      (scheme R N).presheaf.map (homOfLE (show
        T ≤ standardOpen R N j ⊓ standardOpen R N i from
          le_inf (le_trans inf_le_left inf_le_left) inf_le_right)).op
          (standardCoordinateRatioOverlapSection R N i i j) =
        (scheme R N).presheaf.map (homOfLE (show
          T ≤ standardOpen R N j ⊓ standardOpen R N k from inf_le_left)).op
            (standardCoordinateRatioOverlapSection R N k k j) *
          (scheme R N).presheaf.map (homOfLE (show
            T ≤ standardOpen R N k ⊓ standardOpen R N i from
              le_inf (le_trans inf_le_left inf_le_right) inf_le_right)).op
            (standardCoordinateRatioOverlapSection R N i i k) := by
    have hc := congrArg (fun z => (scheme R N).presheaf.map
      (homOfLE (show T ≤ standardOpen R N j ⊓ standardOpen R N k
        from inf_le_left)).op z)
      (standardCoordinateRatioSection_cocycle R N i k j)
    rw [map_mul] at hc
    simp only [standardCoordinateRatioOverlapSection,
      ← ConcreteCategory.comp_apply, ← (scheme R N).presheaf.map_comp] at hc ⊢
    convert hc using 1 <;> congr 2
  have hs :
      M.presheaf.map (homOfLE (show
        T ≤ standardOpen R N j ⊓ standardOpen R N i from
          le_inf (le_trans inf_le_left inf_le_left) inf_le_right)).op
          (M.presheaf.map (homOfLE (show
            standardOpen R N j ⊓ standardOpen R N i ≤ standardOpen R N i
              from inf_le_right)).op s) =
        M.presheaf.map (homOfLE (show
          T ≤ standardOpen R N k ⊓ standardOpen R N i from
            le_inf (le_trans inf_le_left inf_le_right) inf_le_right)).op
          (M.presheaf.map (homOfLE (show
            standardOpen R N k ⊓ standardOpen R N i ≤ standardOpen R N i
              from inf_le_right)).op s) := by
    simp only [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]
    congr 2
  rw [map_pow, map_pow, map_pow, hratio, mul_pow, mul_smul]
  rw [hs, sub_self]

structure StandardTwistExtension
    (M : (scheme R N).Modules) (i : Fin (N + 1))
    (s : Γ(M, standardOpen R N i)) where
  degree : ℕ
  sections (j : Fin (N + 1)) : Γ(M, standardOpen R N j)
  restrict_eq (j : Fin (N + 1)) :
    M.presheaf.map (homOfLE (show
        standardOpen R N j ⊓ standardOpen R N i ≤ standardOpen R N j
          from inf_le_left)).op (sections j) =
      (standardCoordinateRatioOverlapSection R N i i j) ^ degree •
        M.presheaf.map (homOfLE (show
          standardOpen R N j ⊓ standardOpen R N i ≤ standardOpen R N i
            from inf_le_right)).op s
  transition (j k : Fin (N + 1)) :
    M.presheaf.map (homOfLE (show
        standardOpen R N j ⊓ standardOpen R N k ≤ standardOpen R N j
          from inf_le_left)).op (sections j) =
      (standardCoordinateRatioOverlapSection R N k k j) ^ degree •
        M.presheaf.map (homOfLE (show
          standardOpen R N j ⊓ standardOpen R N k ≤ standardOpen R N k
            from inf_le_right)).op (sections k)

lemma StandardTwistExtension.sections_source
    {M : (scheme R N).Modules} {i : Fin (N + 1)}
    {s : Γ(M, standardOpen R N i)}
    (E : StandardTwistExtension R N M i s) : E.sections i = s := by
  have h := E.restrict_eq i
  simp only [standardCoordinateRatioOverlapSection,
    standardCoordinateRatioSection_self, map_one, one_pow, one_smul] at h
  let k := homOfLE (show
    standardOpen R N i ⊓ standardOpen R N i ≤ standardOpen R N i from inf_le_left)
  haveI : IsIso k := homOfLE_isIso_of_eq _ (inf_idem _)
  exact (ConcreteCategory.bijective_of_isIso (M.presheaf.map k.op)).1 h

set_option maxHeartbeats 2000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma exists_standardTwistExtension
    (M : (scheme R N).Modules) [M.IsQuasicoherent]
    (i : Fin (N + 1)) (s : Γ(M, standardOpen R N i)) :
    Nonempty (StandardTwistExtension R N M i s) := by
  obtain ⟨E⟩ := exists_standardChartExtension R N M i s
  have hEach (j k : Fin (N + 1)) : ∃ n : ℕ,
      (standardCoordinateRatioOverlapSection R N i k j) ^ n •
        E.discrepancy R N j k = 0 :=
    exists_pow_smul_eq_zero_on_standardChart_overlap R N M i k j
      (E.discrepancy R N j k) (E.discrepancy_restrict R N j k)
  choose n hn using hEach
  let P := ⨆ j, ⨆ k, n j k
  have hnP (j k : Fin (N + 1)) : n j k ≤ P :=
    le_trans (le_ciSup (Finite.bddAbove_range (n j)) k)
      (le_ciSup (Finite.bddAbove_range (fun j => ⨆ k, n j k)) j)
  have hkill (j k : Fin (N + 1)) :
      (standardCoordinateRatioOverlapSection R N i k j) ^ P •
        E.discrepancy R N j k = 0 := by
    rw [show P = (P - n j k) + n j k from
      (Nat.sub_add_cancel (hnP j k)).symm, pow_add, mul_smul, hn j k, smul_zero]
  let t (j : Fin (N + 1)) : Γ(M, standardOpen R N j) :=
    (standardCoordinateRatioSection R N i j) ^ P • E.sections j
  refine ⟨⟨E.exponent + P, t, ?_, ?_⟩⟩
  · intro j
    dsimp [t]
    erw [M.map_smul]
    rw [map_pow, E.restrict_eq]
    change (standardCoordinateRatioOverlapSection R N i i j) ^ P •
        ((standardCoordinateRatioOverlapSection R N i i j) ^ E.exponent •
          M.presheaf.map (homOfLE (show
            standardOpen R N j ⊓ standardOpen R N i ≤ standardOpen R N i
              from inf_le_right)).op s) = _
    rw [← mul_smul, ← pow_add, Nat.add_comm]
  · intro j k
    let A := standardCoordinateRatioOverlapSection R N i k j
    let B := (scheme R N).presheaf.map (homOfLE (show
        standardOpen R N j ⊓ standardOpen R N k ≤ standardOpen R N k
          from inf_le_right)).op (standardCoordinateRatioSection R N i k)
    let C := standardCoordinateRatioOverlapSection R N k k j
    have hABC : A = C * B := by
      exact standardCoordinateRatioSection_cocycle R N i k j
    have hEq : A ^ P •
        M.presheaf.map (homOfLE (show
          standardOpen R N j ⊓ standardOpen R N k ≤ standardOpen R N j
            from inf_le_left)).op (E.sections j) =
      A ^ P • (C ^ E.exponent •
        M.presheaf.map (homOfLE (show
          standardOpen R N j ⊓ standardOpen R N k ≤ standardOpen R N k
            from inf_le_right)).op (E.sections k)) := by
      rw [← sub_eq_zero, ← smul_sub]
      exact hkill j k
    dsimp [t]
    erw [M.map_smul, M.map_smul]
    rw [map_pow, map_pow]
    change A ^ P •
        M.presheaf.map (homOfLE (show
          standardOpen R N j ⊓ standardOpen R N k ≤ standardOpen R N j
            from inf_le_left)).op (E.sections j) =
      C ^ (E.exponent + P) • (B ^ P •
        M.presheaf.map (homOfLE (show
          standardOpen R N j ⊓ standardOpen R N k ≤ standardOpen R N k
            from inf_le_right)).op (E.sections k))
    rw [hEq]
    rw [← mul_smul, ← mul_smul]
    congr 1
    rw [hABC, mul_pow, pow_add]
    ring

end

end Submission.ProjectiveSpace
