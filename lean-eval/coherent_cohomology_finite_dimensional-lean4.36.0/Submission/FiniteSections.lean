import Submission.Noetherian

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits

namespace Submission

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

noncomputable def generatingSectionsOfOverTop
    {X : Scheme.{0}} (M : X.Modules)
    (G : (M.over (⊤ : X.Opens)).GeneratingSections) :
    M.GeneratingSections := by
  let E := Scheme.Modules.overEquiv (⊤ : X.Opens)
  let MU := M.restrict (⊤ : X.Opens).ι
  let eMU : E.functor.obj (M.over (⊤ : X.Opens)) ≅ MU :=
    (Scheme.Modules.overFunctorEquiv (⊤ : X.Opens)).app M
  let GU₀ := G.map E.functor (Iso.refl _)
  let GU := SheafOfModules.GeneratingSections.equivOfIso eMU GU₀
  let e := X.topIso
  let F := Scheme.Modules.restrictFunctor.{0} e.inv
  let hF : PreservesColimitsOfSize.{0, 0} F := inferInstance
  let GN₀ := @SheafOfModules.GeneratingSections.map
    (C := ((⊤ : X.Opens) : Scheme.{0}).Opens)
    (J := Opens.grothendieckTopology ((⊤ : X.Opens) : Scheme.{0}))
    (R := ((⊤ : X.Opens) : Scheme.{0}).ringCatSheaf)
    (C' := X.Opens)
    (J' := Opens.grothendieckTopology X)
    (S := X.ringCatSheaf) (M := _)
    _ _ _ _ _ _ GU F hF (Scheme.Modules.restrictUnitIso e.inv).symm
  let eN : F.obj MU ≅ M :=
    (Scheme.Modules.restrictFunctorComp e.inv e.hom).symm.app M ≪≫
      (Scheme.Modules.restrictFunctorCongr e.inv_hom_id).app M ≪≫
      (Scheme.Modules.restrictFunctorId.app M)
  exact SheafOfModules.GeneratingSections.equivOfIso eN GN₀

noncomputable instance generatingSectionsOfOverTop_isFiniteType
    {X : Scheme.{0}} (M : X.Modules)
    (G : (M.over (⊤ : X.Opens)).GeneratingSections) [G.IsFiniteType] :
    (generatingSectionsOfOverTop M G).IsFiniteType where
  finite := by
    change Finite G.I
    infer_instance

private lemma generatingSections_transport_I
    {X : Scheme.{0}} (M : X.Modules) {U V : X.Opens} (h : U = V)
    (G : (M.over U).GeneratingSections) :
    (h ▸ G).I = G.I := by
  cases h
  rfl

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem finite_sections_of_coherent_on_spec
    (K : Type) [Field K] (M : (Spec (.of K)).Modules)
    [M.IsFinitePresentation] :
    Module.Finite K
      ((moduleSpecΓFunctor (R := CommRingCat.of K)).obj M) := by
  obtain ⟨p, hp⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  letI : p.IsFiniteType := hp
  letI : Subsingleton (PrimeSpectrum K) :=
    (PrimeSpectrum.subsingleton_iff_isField_of_isReduced (R := K)).2
      (Field.toIsField K)
  let x : Spec (.of K) := ⟨⊥, inferInstance⟩
  have hcover : IsOpenCover p.X :=
    (Opens.coversTop_iff (Spec (.of K)) p.X).1 p.coversTop
  obtain ⟨i, hi⟩ := hcover.exists_mem x
  have htop : p.X i = ⊤ := by
    apply top_unique
    intro y hy
    simpa [Subsingleton.elim y x] using hi
  letI : (p.generators i).IsFiniteType := hp.isFiniteType i
  let Gtop : (M.over (⊤ : (Spec (.of K)).Opens)).GeneratingSections :=
    htop ▸ p.generators i
  have hGtop : Gtop.IsFiniteType :=
    { finite := by
        let e : Gtop.I ≃ (p.generators i).I :=
          Equiv.cast (generatingSections_transport_I M htop (p.generators i))
        exact Finite.of_equiv (p.generators i).I e.symm }
  let G := generatingSectionsOfOverTop M Gtop
  have hG : G.IsFiniteType :=
    @generatingSectionsOfOverTop_isFiniteType _ M Gtop hGtop
  exact @Coherence.finiteModuleOfFiniteGeneratingSections (.of K) M
    inferInstance G hG

end

end Submission
