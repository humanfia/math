import Submission.ModuleSupport
import Submission.ClosedImmersionHigherDirectImage

open CategoryTheory AlgebraicGeometry TopologicalSpace PrimeSpectrum

namespace Submission.ProperSupport

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable {X : Scheme.{0}} [IsIntegral X]

private noncomputable def moduleStalkIso
    {M N : X.Modules} (e : M ≅ N) (x : X) :
    M.presheaf.stalk x ≅ N.presheaf.stalk x :=
  (Scheme.Modules.toPresheaf X ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat x).mapIso e

private theorem nontrivial_of_iso
    {A B : AddCommGrpCat} (e : A ≅ B) [Nontrivial A] :
    Nontrivial B :=
  e.addCommGroupIsoToAddEquiv.injective.nontrivial

private theorem nontrivial_of_iso_symm
    {A B : AddCommGrpCat} (e : A ≅ B) [Nontrivial B] :
    Nontrivial A :=
  e.symm.addCommGroupIsoToAddEquiv.injective.nontrivial

set_option maxHeartbeats 8000000 in
theorem nontrivial_stalk_of_nontrivial_generic_stalk
    (M : X.Modules) [M.IsFinitePresentation]
    (hη : Nontrivial (M.presheaf.stalk (genericPoint X)))
    (x : X) :
    Nontrivial (M.presheaf.stalk x) := by
  obtain ⟨U₀, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset
      (X := X) (U := ⊤) (x := x) (by simp)
  let U : X.affineOpens := ⟨U₀, hU⟩
  have hηU : genericPoint X ∈ (U : X.Opens) :=
    ((genericPoint_spec X).mem_open_set_iff U.1.isOpen).mpr
      (by simpa using (show (U.1 : Set X).Nonempty from ⟨x, hxU⟩))
  let xU : (U : Scheme) := ⟨x, hxU⟩
  let ηU : (U : Scheme) := ⟨genericPoint X, hηU⟩
  letI : Nonempty (U : Scheme) := ⟨xU⟩
  let MU := (Scheme.Modules.restrictFunctor U.1.ι).obj M
  let e := U.2.isoSpec
  let N := (Scheme.Modules.restrictFunctor e.inv).obj MU
  let p : Spec Γ(X, U.1) := e.hom xU
  let η : Spec Γ(X, U.1) := genericPoint (Spec Γ(X, U.1))
  letI : MU.IsFinitePresentation :=
    Submission.ProjectiveMorphisms.restrict_isFinitePresentation U.1.ι M
  letI : N.IsFinitePresentation :=
    Submission.ProjectiveMorphisms.restrict_isFinitePresentation e.inv MU
  letI : N.IsQuasicoherent := inferInstance
  let A : ModuleCat Γ(X, U.1) :=
    (moduleSpecΓFunctor (R := Γ(X, U.1))).obj N
  obtain ⟨G, hG⟩ :=
    Submission.exists_finiteGeneratingSections_of_isFiniteType
      Γ(X, U.1) N
  letI : G.IsFiniteType := hG
  letI : Module.Finite Γ(X, U.1) A :=
    Submission.Coherence.finiteModuleOfFiniteGeneratingSections N G
  have hpη : e.hom ηU = η := by
    exact U.2.primeIdealOf_genericPoint
  haveI hMη : Nontrivial
      ((Scheme.Modules.toPresheaf X ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat (genericPoint X)).obj M) := by
    exact hη
  let eηU := Scheme.Modules.restrictStalkNatIso U.1.ι ηU
  let eηU' :
      MU.presheaf.stalk ηU ≅ M.presheaf.stalk (genericPoint X) :=
    eηU.app M ≪≫ M.presheaf.stalkCongr
      (Inseparable.of_eq (by rfl))
  haveI hMUη : Nontrivial (MU.presheaf.stalk ηU) := by
    exact nontrivial_of_iso_symm eηU'
  let epη := Scheme.Modules.restrictStalkNatIso e.inv η
  have heinvη : e.inv η = ηU := by
    apply e.hom.injective
    simp [hpη]
  let epη' :
      N.presheaf.stalk η ≅ MU.presheaf.stalk ηU :=
    epη.app MU ≪≫ MU.presheaf.stalkCongr
      (Inseparable.of_eq heinvη)
  haveI hNη : Nontrivial (N.presheaf.stalk η) := by
    exact nontrivial_of_iso_symm epη'
  haveI : IsIso N.fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
  let eΓ : (tilde A).presheaf.stalk η ≅ N.presheaf.stalk η :=
    moduleStalkIso (asIso N.fromTildeΓ) η
  haveI htildeη : Nontrivial ((tilde A).presheaf.stalk η) := by
    exact nontrivial_of_iso_symm eΓ
  have hηsupp :
      (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Γ(X, U.1)) ∈
        Module.support Γ(X, U.1) A := by
    apply (mem_support_iff_tilde_stalk_nontrivial A _).mpr
    let η₀ : PrimeSpectrum Γ(X, U.1) :=
      ⟨⊥, Ideal.isPrime_bot⟩
    have hη₀ : η = η₀ :=
      genericPoint_eq_bot_of_affine Γ(X, U.1)
    let eη₀ :
        (tilde A).presheaf.stalk η ≅
          (tilde A).presheaf.stalk η₀ :=
      (tilde A).presheaf.stalkCongr (Inseparable.of_eq hη₀)
    exact nontrivial_of_iso eη₀
  have hsupp : Module.support Γ(X, U.1) A = Set.univ :=
    support_eq_univ_of_generic_mem hηsupp
  have hp : p ∈ Module.support Γ(X, U.1) A := by
    rw [hsupp]
    trivial
  haveI htildep : Nontrivial ((tilde A).presheaf.stalk p) :=
    (mem_support_iff_tilde_stalk_nontrivial A p).mp hp
  let eΓp : (tilde A).presheaf.stalk p ≅ N.presheaf.stalk p :=
    moduleStalkIso (asIso N.fromTildeΓ) p
  haveI hNp : Nontrivial (N.presheaf.stalk p) :=
    nontrivial_of_iso eΓp
  let epx := Scheme.Modules.restrictStalkNatIso e.inv p
  have heinvp : e.inv p = xU := by
    apply e.hom.injective
    simp [p]
  let epx' :
      N.presheaf.stalk p ≅ MU.presheaf.stalk xU :=
    epx.app MU ≪≫ MU.presheaf.stalkCongr
      (Inseparable.of_eq heinvp)
  haveI hMUx : Nontrivial (MU.presheaf.stalk xU) :=
    nontrivial_of_iso epx'
  let ex := Scheme.Modules.restrictStalkNatIso U.1.ι xU
  let ex' :
      MU.presheaf.stalk xU ≅ M.presheaf.stalk x :=
    ex.app M ≪≫ M.presheaf.stalkCongr
      (Inseparable.of_eq (by rfl))
  exact nontrivial_of_iso ex'

/-- The set of points where a module sheaf has a nontrivial stalk. -/
def stalkSupport (M : X.Modules) : Set X :=
  {x | Nontrivial (M.presheaf.stalk x)}

theorem stalkSupport_eq_univ_of_nontrivial_generic_stalk
    (M : X.Modules) [M.IsFinitePresentation]
    (hη : Nontrivial (M.presheaf.stalk (genericPoint X))) :
    stalkSupport M = Set.univ := by
  apply Set.eq_univ_of_univ_subset
  intro x _
  exact nontrivial_stalk_of_nontrivial_generic_stalk M hη x

theorem stalkSupport_ssubset_univ_of_subsingleton_generic_stalk
    (M : X.Modules)
    (hη : Subsingleton (M.presheaf.stalk (genericPoint X))) :
    stalkSupport M ⊂ Set.univ := by
  rw [Set.ssubset_univ_iff]
  intro htop
  have hmem : genericPoint X ∈ stalkSupport M :=
    htop.ge (Set.mem_univ _)
  exact (not_nontrivial_iff_subsingleton.mpr hη) hmem

end

end Submission.ProperSupport
