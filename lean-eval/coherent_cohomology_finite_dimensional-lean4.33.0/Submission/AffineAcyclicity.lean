import Submission.Flasque
import Submission.Noetherian
import Submission.AffineAcyclicity.Injective
import Submission.AffineAcyclicity.Transport
import Mathlib.Topology.Sheaves.Over

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.Abelian
open AlgebraicGeometry

namespace Submission.AffineAcyclicity

universe u

noncomputable section

variable {T : Type u} [TopologicalSpace T]

abbrev J := Opens.grothendieckTopology T

theorem subsingleton_sheafH_succ_of_isFlasque
    (F : Sheaf J AddCommGrpCat.{u})
    [TopCat.Presheaf.IsFlasque (X := TopCat.of T) F.obj] (n : ℕ) :
    Subsingleton (F.H (n + 1)) := by
  apply subsingleton_of_forall_eq 0
  intro x
  induction n generalizing F with
  | zero =>
      let S := ShortComplex.mk (Injective.ι F)
        (cokernel.π (Injective.ι F)) (cokernel.condition (Injective.ι F))
      have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
      letI : TopCat.Presheaf.IsFlasque (X := TopCat.of T) S.X₂.obj :=
        Submission.Cech.isFlasque_of_injective S.X₂
      letI : TopCat.Presheaf.IsFlasque (X := TopCat.of T) S.X₃.obj :=
        TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hS
      let A := (constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))
      obtain ⟨q, hq⟩ := Ext.covariant_sequence_exact₁ A hS x
        (Ext.eq_zero_of_injective _) rfl
      haveI : Epi (S.g.hom.app (op (⊤ : Opens T))) :=
        TopCat.Sheaf.IsFlasque.epi_of_shortExact hS
      obtain ⟨i, hi⟩ := (AddCommGrpCat.epi_iff_surjective
        (S.g.hom.app (op (⊤ : Opens T)))).mp inferInstance
          (Sheaf.H.equiv₀ S.X₃ isTerminalTop q)
      let z : S.X₂.H 0 := (Sheaf.H.equiv₀ S.X₂ isTerminalTop).symm i
      have hz : Sheaf.H.map S.g 0 z = q := by
        apply (Sheaf.H.equiv₀ S.X₃ isTerminalTop).injective
        rw [← Sheaf.H.equiv₀_naturality]
        simpa [z] using hi
      rw [← hq, ← hz, Sheaf.H.map_apply]
      simp only [Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass,
        Ext.comp_zero]
  | succ n ih =>
      let S := ShortComplex.mk (Injective.ι F)
        (cokernel.π (Injective.ι F)) (cokernel.condition (Injective.ι F))
      have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
      letI : TopCat.Presheaf.IsFlasque (X := TopCat.of T) S.X₂.obj :=
        Submission.Cech.isFlasque_of_injective S.X₂
      letI : TopCat.Presheaf.IsFlasque (X := TopCat.of T) S.X₃.obj :=
        TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hS
      let A := (constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))
      obtain ⟨q, hq⟩ := Ext.covariant_sequence_exact₁ A hS x
        (Ext.eq_zero_of_injective _) rfl
      rw [← hq, ih S.X₃ q]
      simp

theorem isZero_sheafH_of_isFlasque
    (F : Sheaf J AddCommGrpCat.{u})
    [TopCat.Presheaf.IsFlasque (X := TopCat.of T) F.obj] (n : ℕ) :
    IsZero (AddCommGrpCat.of (F.H (n + 1))) := by
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  exact subsingleton_sheafH_succ_of_isFlasque F n

theorem tilde_map_mono {R : CommRingCat.{0}} {M N : ModuleCat R}
    (f : M ⟶ N) [Mono f] : Mono (tilde.map f) := by
  let F := tilde.functor R
  let G := moduleSpecΓFunctor (R := R)
  let tf := F.map f
  let K := kernel tf
  letI : K.IsQuasicoherent := Coherence.kernel_isQuasicoherent_affine tf
  letI : G.IsRightAdjoint := tilde.adjunction.isRightAdjoint
  letI : PreservesFiniteLimits G := inferInstance
  let eM := (tilde.toTildeΓNatIso (R := R)).app M
  let eN := (tilde.toTildeΓNatIso (R := R)).app N
  have hnat := (tilde.toTildeΓNatIso (R := R)).hom.naturality f
  change f ≫ eN.hom = eM.hom ≫ G.map tf at hnat
  have hGtf : G.map tf = eM.inv ≫ f ≫ eN.hom := by
    apply (cancel_epi eM.hom).1
    rw [← hnat]
    simp
  have hmono : Mono (eM.inv ≫ f ≫ eN.hom) := by
    dsimp [eM, eN]
    infer_instance
  letI : Mono (G.map tf) := hGtf ▸ hmono
  haveI : Mono (G.map (kernel.ι tf)) := Functor.map_mono G _
  have hk : G.map (kernel.ι tf) = 0 := by
    apply zero_of_comp_mono (G.map tf)
    rw [← G.map_comp, kernel.condition, G.map_zero]
  have hGK : IsZero (G.obj K) := IsZero.of_mono_eq_zero _ hk
  have hFGK : IsZero (F.obj (G.obj K)) := Functor.map_isZero F hGK
  have hK : IsZero K := hFGK.of_iso (asIso K.fromTildeΓ).symm
  change Mono tf
  exact Abelian.mono_of_kernel_ι_eq_zero tf (hK.eq_of_src _ _)

noncomputable instance tilde_preservesMonomorphisms (R : CommRingCat.{0}) :
    (tilde.functor R).PreservesMonomorphisms where
  preserves f _ := tilde_map_mono f

noncomputable instance tilde_preservesFiniteLimits (R : CommRingCat.{0}) :
    PreservesFiniteLimits (tilde.functor R) := by
  letI : (tilde.functor R).PreservesHomology :=
    Functor.preservesHomology_of_preservesMonos_and_cokernels (tilde.functor R)
  exact (tilde.functor R).preservesFiniteLimits_of_preservesHomology

theorem shortExact_tilde {R : CommRingCat.{0}}
    (S : ShortComplex (ModuleCat R)) (hS : S.ShortExact) :
    (S.map (tilde.functor R)).ShortExact :=
  hS.map_of_exact (tilde.functor R)

noncomputable def tildeSheafShortComplex {R : CommRingCat.{0}}
    (S : ShortComplex (ModuleCat R)) :
    ShortComplex (Sheaf (Opens.grothendieckTopology (Spec R)) AddCommGrpCat) := by
  let F := SheafOfModules.toSheaf (Spec R).ringCatSheaf
  letI : F.Additive := by
    dsimp [F]
    infer_instance
  letI : F.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive _
  letI : PreservesFiniteLimits F := by
    dsimp [F]
    infer_instance
  exact @ShortComplex.map _ _ _ _ _ _ (S.map (tilde.functor R)) F
    (Functor.preservesZeroMorphisms_of_additive F)

set_option backward.isDefEq.respectTransparency false in
theorem shortExact_tilde_toSheaf {R : CommRingCat.{0}}
    (S : ShortComplex (ModuleCat R)) (hS : S.ShortExact) :
    (tildeSheafShortComplex S).ShortExact := by
  let T := S.map (tilde.functor R)
  let F := SheafOfModules.toSheaf (Spec R).ringCatSheaf
  letI : F.Additive := by
    dsimp [F]
    infer_instance
  letI : F.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive _
  letI : PreservesFiniteLimits F := by
    dsimp [F]
    infer_instance
  let A := T.map F
  have hT : T.ShortExact := shortExact_tilde S hS
  letI : Mono T.f := hT.mono_f
  letI : Epi S.g := hS.epi_g
  unfold tildeSheafShortComplex
  change A.ShortExact
  letI : Mono A.f := Functor.map_mono F T.f
  letI : Epi A.g := by
    dsimp [A, T, F]
    exact tilde_map_epi_of_epi S.g
  refine { exact := ?_ }
  exact ShortComplex.exact_of_f_is_kernel A
    (KernelFork.mapIsLimit _ hT.fIsKernel F)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 0 in
theorem subsingleton_sheafH_succ_tilde
    (R : CommRingCat.{0}) [IsNoetherianRing R]
    (M : ModuleCat R) (n : ℕ) :
    Subsingleton ((tilde M).sheaf.H (n + 1)) := by
  apply subsingleton_of_forall_eq 0
  intro x
  induction n generalizing M with
  | zero =>
      let S := ShortComplex.mk (Injective.ι M)
        (cokernel.π (Injective.ι M)) (cokernel.condition (Injective.ι M))
      have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
      let A := tildeSheafShortComplex S
      have hA : A.ShortExact := shortExact_tilde_toSheaf S hS
      letI : TopCat.Presheaf.IsFlasque (X := Spec R) A.X₂.obj := by
        dsimp [A, tildeSheafShortComplex, S]
        exact isFlasque_tilde_of_injective R S.X₂
      let C := (constantSheaf (Opens.grothendieckTopology (Spec R))
        AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ))
      change A.X₁.H 1 at x
      obtain ⟨q, hq⟩ := Ext.covariant_sequence_exact₁ C hA x (by
        haveI : Subsingleton (A.X₂.H 1) :=
          (AddCommGrpCat.isZero_iff_subsingleton.mp
            (isZero_sheafH_of_isFlasque A.X₂ 0))
        exact Subsingleton.elim _ _) rfl
      let q0 : (modulesSpecToSheaf.obj (tilde S.X₃)).presheaf.obj (op ⊤) :=
        Sheaf.H.equiv₀ A.X₃ isTerminalTop q
      let y : S.X₃ := (tilde.isoTop S.X₃).inv q0
      letI : Epi S.g := hS.epi_g
      obtain ⟨i, hi⟩ := (ModuleCat.epi_iff_surjective S.g).mp inferInstance y
      let z : A.X₂.H 0 := (Sheaf.H.equiv₀ A.X₂ isTerminalTop).symm
        ((tilde.isoTop S.X₂).hom i)
      have hz : Sheaf.H.map A.g 0 z = q := by
        apply (Sheaf.H.equiv₀ A.X₃ isTerminalTop).injective
        rw [← Sheaf.H.equiv₀_naturality]
        dsimp [z, q0, A, tildeSheafShortComplex]
        simp only [AddEquiv.apply_symm_apply]
        change (modulesSpecToSheaf.map (tilde.map S.g)).hom.app (op ⊤)
            ((tilde.isoTop S.X₂).hom i) = q0
        have hmap := ConcreteCategory.congr_hom
          (tilde.toOpen_map_app S.g ⊤) i
        change (modulesSpecToSheaf.map (tilde.map S.g)).hom.app (op ⊤)
            ((tilde.isoTop S.X₂).hom i) = (tilde.isoTop S.X₃).hom (S.g i) at hmap
        rw [hmap, hi]
        exact (tilde.isoTop S.X₃).inv_hom_id_apply q0
      rw [← hq, ← hz, Sheaf.H.map_apply]
      simp only [Ext.comp_assoc_of_second_deg_zero, hA.comp_extClass,
        Ext.comp_zero]
  | succ n ih =>
      let S := ShortComplex.mk (Injective.ι M)
        (cokernel.π (Injective.ι M)) (cokernel.condition (Injective.ι M))
      have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
      let A := tildeSheafShortComplex S
      have hA : A.ShortExact := shortExact_tilde_toSheaf S hS
      letI : TopCat.Presheaf.IsFlasque (X := Spec R) A.X₂.obj := by
        dsimp [A, tildeSheafShortComplex, S]
        exact isFlasque_tilde_of_injective R S.X₂
      let C := (constantSheaf (Opens.grothendieckTopology (Spec R))
        AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ))
      change A.X₁.H (n + 1 + 1) at x
      obtain ⟨q, hq⟩ := Ext.covariant_sequence_exact₁ C hA x (by
        haveI : Subsingleton (A.X₂.H (n + 1 + 1)) :=
          (AddCommGrpCat.isZero_iff_subsingleton.mp
            (isZero_sheafH_of_isFlasque A.X₂ (n + 1)))
        exact Subsingleton.elim _ _) rfl
      change (tilde S.X₃).sheaf.H (n + 1) at q
      rw [← hq, ih S.X₃ q]
      simp

theorem isZero_sheafH_tilde
    (R : CommRingCat.{0}) [IsNoetherianRing R]
    (M : ModuleCat R) (n : ℕ) :
    IsZero (AddCommGrpCat.of ((tilde M).sheaf.H (n + 1))) := by
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  exact subsingleton_sheafH_succ_tilde R M n

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 0 in
theorem isZero_sheafH
    (X : Scheme.{0}) [IsAffine X] [IsLocallyNoetherian X]
    (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) :
    IsZero (AddCommGrpCat.of (M.sheaf.H (n + 1))) := by
  let H := X.isoSpec
  let N := M.restrict H.inv
  letI : N.IsQuasicoherent := by
    dsimp [N]
    infer_instance
  letI : IsNoetherianRing Γ(X, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top X⟩
  letI : IsIso N.fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
  let Q : ModuleCat Γ(X, ⊤) :=
    (modulesSpecToSheaf.obj N).presheaf.obj (op ⊤)
  let eTilde : (tilde Q).sheaf ≅ N.sheaf :=
    (SheafOfModules.toSheaf (Spec Γ(X, ⊤)).ringCatSheaf).mapIso
      (asIso N.fromTildeΓ)
  let eRestrict : N.sheaf ≅
      (topSheafEquiv (Scheme.forgetToTop.mapIso H)).functor.obj M.sheaf :=
    restrictIsoTopSheafEquiv H M
  let e := eTilde ≪≫ eRestrict
  letI : Subsingleton ((tilde Q).sheaf.H (n + 1)) := by
    exact subsingleton_sheafH_succ_tilde Γ(X, ⊤) Q n
  let eCoh := sheafHCongr e (n + 1)
  letI : Subsingleton
      (((topSheafEquiv (Scheme.forgetToTop.mapIso H)).functor.obj M.sheaf).H
        (n + 1)) :=
    eCoh.surjective.subsingleton
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  change Subsingleton (M.sheaf.H (n + 1))
  refine ⟨fun x y => ?_⟩
  apply (topSheafCohomologyAddEquiv
    (Scheme.forgetToTop.mapIso H) M.sheaf (n + 1)).injective
  exact Subsingleton.elim _ _

noncomputable def openImmersionTerminal (U : Opens T) : Over U :=
  Over.mk (𝟙 U)

noncomputable def openImmersionTerminalIsTerminal (U : Opens T) :
    IsTerminal (openImmersionTerminal U) := by
  dsimp [openImmersionTerminal]
  exact Over.mkIdTerminal

noncomputable def openImmersionImageTerminal (U : Opens T) : Opens U :=
  U.overEquivalence.functor.obj (openImmersionTerminal U)

noncomputable def openImmersionImageTerminalIsTerminal (U : Opens T) :
    IsTerminal (openImmersionImageTerminal U) :=
  IsTerminal.ofIso isTerminalTop (eqToIso (by
    apply Opens.ext
    ext x
    simp [openImmersionImageTerminal, openImmersionTerminal,
      Opens.overEquivalence]))

noncomputable instance sheafEquivOver_additive (U : Opens T) :
    (U.sheafEquivOver (A := AddCommGrpCat.{u})).functor.Additive :=
  Functor.additive_of_preserves_binary_products _

noncomputable def openImmersionValueAddEquiv (U : Opens T)
    (F : Sheaf (J.over U) AddCommGrpCat.{u}) :
    F.obj.obj (.op (openImmersionTerminal U)) ≃+
      ((U.sheafEquivOver.functor.obj F).obj.obj
        (.op (openImmersionImageTerminal U))) := by
  let e := U.overEquivalence
  let i := F.obj.map (e.unitIso.app (openImmersionTerminal U)).inv.op
  change F.obj.obj (.op (openImmersionTerminal U)) ≃+
    F.obj.obj (.op (e.inverse.obj (e.functor.obj (openImmersionTerminal U))))
  exact (asIso i).addCommGroupIsoToAddEquiv

noncomputable def openImmersionHomAddEquiv (U : Opens T)
    (F : Sheaf (J.over U) AddCommGrpCat.{u}) :
    ((constantSheaf (J.over U) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ F) ≃+
      ((constantSheaf (Opens.grothendieckTopology U) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ U.sheafEquivOver.functor.obj F) :=
  (Probe.constantAddEquivEval (J.over U) F
      (openImmersionTerminalIsTerminal U)).trans
    ((openImmersionValueAddEquiv U F).trans
      (Probe.constantAddEquivEval (Opens.grothendieckTopology U)
        (U.sheafEquivOver.functor.obj F)
        (openImmersionImageTerminalIsTerminal U)).symm)

theorem openImmersionHomAddEquiv_naturality (U : Opens T)
    {F G : Sheaf (J.over U) AddCommGrpCat.{u}} (a :
      (constantSheaf (J.over U) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ F)
    (g : F ⟶ G) :
    openImmersionHomAddEquiv U G (a ≫ g) =
      openImmersionHomAddEquiv U F a ≫ U.sheafEquivOver.functor.map g := by
  apply (Probe.constantAddEquivEval (Opens.grothendieckTopology U)
    (U.sheafEquivOver.functor.obj G)
    (openImmersionImageTerminalIsTerminal U)).injective
  rw [Probe.constantAddEquivEval_naturality]
  dsimp [openImmersionHomAddEquiv]
  simp only [AddEquiv.apply_symm_apply]
  change openImmersionValueAddEquiv U G
      (Probe.constantAddEquivEval (J.over U) G
        (openImmersionTerminalIsTerminal U) (a ≫ g)) =
    (U.sheafEquivOver.functor.map g).hom.app
      (.op (openImmersionImageTerminal U))
        (openImmersionValueAddEquiv U F
          (Probe.constantAddEquivEval (J.over U) F
            (openImmersionTerminalIsTerminal U) a))
  rw [Probe.constantAddEquivEval_naturality]
  dsimp [openImmersionValueAddEquiv]
  exact ConcreteCategory.congr_hom
    (g.hom.naturality
      (U.overEquivalence.unitIso.app (openImmersionTerminal U)).inv.op).symm _

noncomputable def openImmersionPushforwardAddEquiv (U : Opens T)
    (F : Sheaf (J.over U) AddCommGrpCat.{u}) (n : ℕ) :
    F.H n ≃+ (U.sheafEquivOver.functor.obj F).H n :=
  Probe.ExtLift.extAddEquiv U.sheafEquivOver.functor
    ((constantSheaf (J.over U) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ)))
    ((constantSheaf (Opens.grothendieckTopology U) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ)))
    (openImmersionHomAddEquiv U)
    (fun a g => openImmersionHomAddEquiv_naturality U a g)
    (injectiveResolution F) n

theorem openImmersionPushforwardAddEquiv_naturality (U : Opens T)
    {F G : Sheaf (J.over U) AddCommGrpCat.{u}} (g : F ⟶ G)
    (n : ℕ) (x : F.H n) :
    openImmersionPushforwardAddEquiv U G n (Sheaf.H.map g n x) =
      Sheaf.H.map (U.sheafEquivOver.functor.map g) n
        (openImmersionPushforwardAddEquiv U F n x) := by
  exact Probe.ExtLift.extAddEquiv_naturality U.sheafEquivOver.functor
    ((constantSheaf (J.over U) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ)))
    ((constantSheaf (Opens.grothendieckTopology U) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ)))
    (openImmersionHomAddEquiv U)
    (fun a h => openImmersionHomAddEquiv_naturality U a h)
    (injectiveResolution F) (injectiveResolution G) g
    (Probe.ExtLift.descHom (injectiveResolution F) (injectiveResolution G) g) n x

end

end Submission.AffineAcyclicity
