import Submission.Noetherian

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits

namespace Submission

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

private noncomputable def restrictGeneratingSections
    {X : Scheme.{0}} (M : X.Modules) {U V : X.Opens} (hVU : V ≤ U)
    (G : (M.over U).GeneratingSections) :
    (M.over V).GeneratingSections := by
  let f : V ⟶ U := homOfLE hVU
  let G' := G.map (SheafOfModules.overMap X.ringCatSheaf f)
    (SheafOfModules.overMapUnitIso f).symm
  exact SheafOfModules.GeneratingSections.equivOfIso
    ((SheafOfModules.overFunctorMap X.ringCatSheaf f).app M) G'

private noncomputable instance restrictGeneratingSections_isFiniteType
    {X : Scheme.{0}} (M : X.Modules) {U V : X.Opens} (hVU : V ≤ U)
    (G : (M.over U).GeneratingSections) [G.IsFiniteType] :
    (restrictGeneratingSections M hVU G).IsFiniteType where
  finite := by
    change Finite G.I
    infer_instance

private noncomputable abbrev awayRestriction
    (A : CommRingCat.{0}) (M : (Spec A).Modules) (r : A) :
    (Spec (.of (Localization.Away r))).Modules :=
  M.restrict (Spec.map
    (CommRingCat.ofHom (algebraMap A (Localization.Away r))))

private noncomputable abbrev awaySectionModule
    (A : CommRingCat.{0}) (M : (Spec A).Modules) (r : A) :
    ModuleCat (Localization.Away r) :=
  (moduleSpecΓFunctor (R := CommRingCat.of (Localization.Away r))).obj
    (awayRestriction A M r)

private noncomputable abbrev awaySectionModuleOverA
    (A : CommRingCat.{0}) (M : (Spec A).Modules) (r : A) :
    ModuleCat A :=
  (ModuleCat.restrictScalars
    (algebraMap A (Localization.Away r))).obj
      (awaySectionModule A M r)

private noncomputable def awayGeneratingSections
    (A : CommRingCat.{0}) (M : (Spec A).Modules) (r : A)
    (U : (Spec A).Opens) (hrU : PrimeSpectrum.basicOpen r ≤ U)
    (G : (M.over U).GeneratingSections) :
    (awayRestriction A M r).GeneratingSections := by
  let V : (Spec A).Opens := PrimeSpectrum.basicOpen r
  let GV := restrictGeneratingSections M hrU G
  let E := Scheme.Modules.overEquiv V
  let MV := M.restrict V.ι
  let eMV : E.functor.obj (M.over V) ≅ MV :=
    (Scheme.Modules.overFunctorEquiv V).app M
  let GV₀ := GV.map E.functor (Iso.refl _)
  let GV₁ := SheafOfModules.GeneratingSections.equivOfIso eMV GV₀
  let e := basicOpenIsoSpecAway r
  let F := Scheme.Modules.restrictFunctor.{0} e.inv
  let hF : PreservesColimitsOfSize.{0, 0} F := inferInstance
  let GV₂ := @SheafOfModules.GeneratingSections.map
    (C := (V : Scheme.{0}).Opens)
    (J := Opens.grothendieckTopology (V : Scheme.{0}))
    (R := (V : Scheme.{0}).ringCatSheaf)
    (C' := (Spec (.of (Localization.Away r))).Opens)
    (J' := Opens.grothendieckTopology (Spec (.of (Localization.Away r))))
    (S := (Spec (.of (Localization.Away r))).ringCatSheaf) (M := _)
    _ _ _ _ _ _ GV₁ F hF (Scheme.Modules.restrictUnitIso e.inv).symm
  let j := Spec.map
    (CommRingCat.ofHom (algebraMap A (Localization.Away r)))
  have hj : e.inv ≫ V.ι = j :=
    (Iso.inv_comp_eq e).2
      (basicOpenIsoSpecAway_hom_SpecMap r).symm
  let eN : F.obj MV ≅ awayRestriction A M r :=
    (Scheme.Modules.restrictFunctorComp e.inv V.ι).symm.app M ≪≫
      (Scheme.Modules.restrictFunctorCongr hj).app M
  exact SheafOfModules.GeneratingSections.equivOfIso eN GV₂

private noncomputable instance awayGeneratingSections_isFiniteType
    (A : CommRingCat.{0}) (M : (Spec A).Modules) (r : A)
    (U : (Spec A).Opens) (hrU : PrimeSpectrum.basicOpen r ≤ U)
    (G : (M.over U).GeneratingSections) [G.IsFiniteType] :
    (awayGeneratingSections A M r U hrU G).IsFiniteType where
  finite := by
    have hI : (awayGeneratingSections A M r U hrU G).I = G.I := by
      simp [awayGeneratingSections, restrictGeneratingSections,
        SheafOfModules.GeneratingSections.equivOfIso]
    exact Finite.of_equiv G.I (Equiv.cast hI.symm)

private noncomputable def awaySectionsIso
    (A : CommRingCat.{0}) (M : (Spec A).Modules) (r : A) :
    Γ(awayRestriction A M r, ⊤) ≅
      Γ(M, PrimeSpectrum.basicOpen r) := by
  let j := Spec.map
    (CommRingCat.ofHom (algebraMap A (Localization.Away r)))
  exact M.restrictAppIso j ⊤ ≪≫
    M.presheaf.mapIso (eqToIso (by simp [j])).op

private noncomputable def awaySectionsLinearEquiv
    (A : CommRingCat.{0}) (M : (Spec A).Modules) (r : A) :
    Γ(M, PrimeSpectrum.basicOpen r) ≃ₗ[A]
      awaySectionModuleOverA A M r := by
  let e := awaySectionsIso A M r
  exact
    { toFun := e.inv.hom
      invFun := e.hom.hom
      left_inv := fun x => by
        simp
      right_inv := fun x => by
        simp
      map_add' := fun x y => e.inv.hom.map_add x y
      map_smul' := fun a x => by
        let y : awaySectionModuleOverA A M r := e.inv.hom x
        rw [show e.inv.hom x = y from rfl]
        have he : e.hom.hom (a • y) = a • e.hom.hom y := by
          let j := Spec.map
            (CommRingCat.ofHom (algebraMap A (Localization.Away r)))
          have hj : j ''ᵁ (⊤ : (Spec (.of (Localization.Away r))).Opens) =
              PrimeSpectrum.basicOpen r := by
            rw [Scheme.Hom.image_top_eq_opensRange,
              Scheme.Hom.opensRange_localizationAway]
          let e₁ := M.restrictAppIso j ⊤
          let e₂ := M.presheaf.mapIso (eqToIso hj.symm).op
          let z : awaySectionModule A M r := y
          have h₁ : e₁.hom.hom
              ((algebraMap A (Localization.Away r)) a • z) =
              a • e₁.hom.hom z := by
            exact Scheme.Modules.restrictAppIso_smul_Spec
              (M := M) (CommRingCat.ofHom
                (algebraMap A (Localization.Away r))) a z
          change e₂.hom.hom (e₁.hom.hom
              ((algebraMap A (Localization.Away r)) a • z)) =
            a • e₂.hom.hom (e₁.hom.hom z)
          rw [h₁]
          dsimp [e₂]
          simp only [Functor.mapIso_hom, Iso.op_hom, eqToIso.hom]
          exact M.map_smul_Spec (eqToHom hj.symm).op a (e₁.hom.hom z)
        calc
          e.inv.hom (a • x) = e.inv.hom (a • e.hom.hom y) := by
            rw [show e.hom.hom y = x by simp [y]]
          _ = e.inv.hom (e.hom.hom (a • y)) := by rw [he]
          _ = a • y := by
            simp }

private noncomputable def awayRestrictionLinearMap
    (A : CommRingCat.{0}) (M : (Spec A).Modules) (r : A) :
    (moduleSpecΓFunctor (R := A)).obj M →ₗ[A]
      awaySectionModuleOverA A M r :=
  (awaySectionsLinearEquiv A M r).toLinearMap.comp
    (Coherence.sectionRestrictionLinear M (PrimeSpectrum.basicOpen r))

private noncomputable instance awayRestrictionLinearMap_isLocalized
    (A : CommRingCat.{0}) (M : (Spec A).Modules) [M.IsQuasicoherent]
    (r : A) :
    IsLocalizedModule (Submonoid.powers r)
      (awayRestrictionLinearMap A M r) := by
  let h := Coherence.sectionRestrictionLinear M
    (PrimeSpectrum.basicOpen r)
  have hloc := (isIso_fromTildeΓ_iff_isLocalizing M).mp
    (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M)
  letI : IsLocalizedModule (Submonoid.powers r) h := by
    change IsLocalizedModule (Submonoid.powers r)
      ((modulesSpecToSheaf.obj M).obj.map
        (PrimeSpectrum.basicOpen r).leTop.op).hom
    exact hloc r
  change IsLocalizedModule (Submonoid.powers r)
    ((awaySectionsLinearEquiv A M r).toLinearMap.comp h)
  exact (IsLocalizedModule.comp_iff_of_bijective_left
    (Submonoid.powers r) (awaySectionsLinearEquiv A M r).toLinearMap
      (awaySectionsLinearEquiv A M r).bijective).2
        (show IsLocalizedModule (Submonoid.powers r) h from inferInstance)

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 750000 in
private theorem finite_global_sections_of_isFiniteType
    (A : CommRingCat.{0}) (M : (Spec A).Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] :
    Module.Finite A ((moduleSpecΓFunctor (R := A)).obj M) := by
  obtain ⟨p, hp⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  letI : p.IsFiniteType := hp
  let t : Set A := { r | ∃ i, PrimeSpectrum.basicOpen r ≤ p.X i }
  have ht : Ideal.span t = ⊤ := by
    apply PrimeSpectrum.iSup_basicOpen_eq_top_iff'.mp
    apply top_unique
    have hcover : (⨆ i, p.X i) = ⊤ :=
      (Opens.coversTop_iff (Spec A) p.X).mp p.coversTop
    have hle : (⨆ i, p.X i) ≤
        ⨆ r ∈ t, PrimeSpectrum.basicOpen r := by
      apply iSup_le
      intro i
      obtain ⟨κ, a, ha⟩ :=
        PrimeSpectrum.isBasis_basic_opens.exists_iSup_eq (p.X i)
      rw [ha]
      apply iSup_le
      intro k
      apply le_iSup_of_le (a k)
      apply le_iSup_of_le (show a k ∈ t by
        exact ⟨i, ha ▸ le_iSup (fun k => PrimeSpectrum.basicOpen (a k)) k⟩)
      exact le_rfl
    exact hcover ▸ hle
  let Mloc (g : t) := awaySectionModule A M g.1
  let Rloc (g : t) := Localization.Away g.1
  letI (g : t) : Module A (Mloc g) :=
    show Module A (awaySectionModuleOverA A M g.1) from inferInstance
  letI (g : t) : IsScalarTower A (Rloc g) (Mloc g) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI (g : t) : IsLocalizedModule.Away g.1
      (awayRestrictionLinearMap A M g.1) :=
    awayRestrictionLinearMap_isLocalized A M g.1
  refine Module.Finite.of_localizationSpan' t ht
    (Mₚ := fun g => Mloc g) (Rₚ := fun g => Rloc g)
    (f := fun g => awayRestrictionLinearMap A M g.1)
    (h₂ := fun g => awayRestrictionLinearMap_isLocalized A M g.1) ?_
  intro g
  obtain ⟨i, hi⟩ := g.2
  letI : (p.generators i).IsFiniteType := hp.isFiniteType i
  let G := awayGeneratingSections A M g.1 (p.X i) hi (p.generators i)
  letI : G.IsFiniteType := awayGeneratingSections_isFiniteType
    A M g.1 (p.X i) hi (p.generators i)
  haveI : (awayRestriction A M g.1).IsQuasicoherent := inferInstance
  exact Coherence.finiteModuleOfFiniteGeneratingSections
    (awayRestriction A M g.1) G

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 750000 in
/-- A finite-type quasicoherent module on an affine scheme is generated by
finitely many global sections. -/
theorem exists_finiteGeneratingSections_of_isFiniteType
    (A : CommRingCat.{0}) (M : (Spec A).Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] :
    ∃ G : M.GeneratingSections, G.IsFiniteType := by
  let P : ModuleCat A := (moduleSpecΓFunctor (R := A)).obj M
  letI : Module.Finite A P :=
    finite_global_sections_of_isFiniteType A M
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin
    (R := A) (M := P)
  let q : (ModuleCat.free A).obj (Fin n) ⟶ P :=
    ModuleCat.freeDesc (↾s)
  have hq : Function.Surjective q := by
    intro x
    have hrange : Submodule.span A (Set.range s) ≤ q.hom.range := by
      apply Submodule.span_le.2
      rintro _ ⟨i, rfl⟩
      exact ⟨ModuleCat.freeMk i, by simp [q]⟩
    obtain ⟨y, hy⟩ := hrange (show x ∈ Submodule.span A (Set.range s) by
      rw [hs]
      exact trivial)
    exact ⟨y, hy⟩
  haveI : Epi q := (ModuleCat.epi_iff_surjective q).2 hq
  haveI : IsIso M.fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  let ε := (tilde.adjunction (R := A)).counit.app M
  haveI : IsIso ε := by
    change IsIso M.fromTildeΓ
    infer_instance
  let hmap : Epi (tilde.map q) := by
    change Epi ((tilde.functor A).map q)
    infer_instance
  let hε : Epi ε := by infer_instance
  let eFree : tilde ((ModuleCat.free A).obj (Fin n)) ≅
      SheafOfModules.free (Fin n) := tildeFinsupp (Fin n)
  let hfree : Epi eFree.inv := by infer_instance
  have hcomp : Epi
      ((eFree.inv ≫ tilde.map q) ≫ ε) := by
    constructor
    intro Z f g h
    apply hε.left_cancellation
    apply hmap.left_cancellation
    apply hfree.left_cancellation
    exact h
  let π : SheafOfModules.free (Fin n) ⟶ M :=
    eFree.inv ≫ tilde.map q ≫ ε
  haveI : Epi π := by
    change Epi ((eFree.inv ≫ tilde.map q) ≫ ε)
    exact hcomp
  let G : M.GeneratingSections :=
    { I := Fin n
      s := M.freeHomEquiv π
      epi := by simpa using (inferInstance : Epi π) }
  have hG : G.IsFiniteType :=
    { finite := by
        dsimp [G]
        infer_instance }
  exact ⟨G, hG⟩

end

end Submission
