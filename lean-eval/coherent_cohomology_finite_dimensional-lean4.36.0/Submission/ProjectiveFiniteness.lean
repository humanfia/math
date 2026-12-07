import Submission.FiniteExact
import Submission.ProjectiveCoherence
import Submission.ProjectiveRestrictionComplete
import Submission.ProjectiveTwistGenerators
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

open CategoryTheory AlgebraicGeometry TopologicalSpace TensorProduct
open CategoryTheory.Limits

namespace Submission.ProjectiveSpace

noncomputable section

attribute [local instance] Classical.propDecidable

variable (R : Type) [CommRing R] (N : ℕ)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem toSheaf_map_epi {M P : (scheme R N).Modules} (f : M ⟶ P) [Epi f] :
    Epi ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map f) := by
  let J := Opens.grothendieckTopology (scheme R N)
  let R' := (scheme R N).ringCatSheaf
  let p := Abelian.factorThruImage f.val
  let i := Abelian.image.ι f.val
  have hfac : p ≫ i = f.val := Abelian.image.fac f.val
  let L := PresheafOfModules.sheafification (𝟙 R'.obj)
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 R'.obj)
  have hLf : L.map f.val =
      adj.counit.app M ≫ f ≫ inv (adj.counit.app P) := by
    rw [← cancel_mono (adj.counit.app P)]
    calc
      L.map f.val ≫ adj.counit.app P = adj.counit.app M ≫ f :=
        adj.counit_naturality f
      _ = (adj.counit.app M ≫ f ≫ inv (adj.counit.app P)) ≫
          adj.counit.app P := by simp
  haveI : Epi (L.map f.val) := by
    rw [hLf]
    apply epi_comp
  haveI : Epi (L.map i) := epi_of_epi_fac (by
    rw [← L.map_comp, hfac])
  have hmono : Mono
      ((SheafOfModules.toSheaf R').map (L.map i)) := by
    change Mono ((presheafToSheaf J AddCommGrpCat.{0}).map
      ((PresheafOfModules.toPresheaf R'.obj).map i))
    haveI : Mono ((PresheafOfModules.toPresheaf R'.obj).map i) :=
      Functor.map_mono _ _
    exact Functor.map_mono _ _
  letI : Mono (L.map i) :=
    (SheafOfModules.toSheaf R').mono_of_mono_map hmono
  letI : IsIso (L.map i) := Balanced.isIso_of_mono_of_epi _
  apply (Sheaf.isLocallySurjective_iff_epi'
    AddCommGrpCat.{0}
    ((SheafOfModules.toSheaf R').map f)).1
  change Presheaf.IsLocallySurjective J
    ((PresheafOfModules.toPresheaf R'.obj).map f.val)
  rw [← hfac, Functor.map_comp]
  letI : Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf R'.obj).map p) := by
    apply Presheaf.isLocallySurjective_of_surjective
    intro U
    exact PresheafOfModules.surjective_of_epi p U
  letI : Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf R'.obj).map i) := by
    apply (Presheaf.isLocallySurjective_presheafToSheaf_map_iff J _).1
    change Sheaf.IsLocallySurjective
      ((SheafOfModules.toSheaf R').map (L.map i))
    infer_instance
  infer_instance

noncomputable abbrev cohomologyModule
    (M : (scheme R N).Modules) (degree : ℕ) :
    Module R (M.sheaf.H degree) := by
  letI := Submission.sheafCohomologyGlobalModule M degree
  exact Module.compHom _ (twistGlobalBaseRingHom R N)

theorem cohomology_smul_eq_map (M : (scheme R N).Modules) (degree : ℕ)
    (r : R) (x : M.sheaf.H degree) :
    letI := cohomologyModule R N M degree
    r • x = Sheaf.H.map
      (Submission.sheafCohomologyGlobalScalarHom M
        (twistGlobalBaseSection R N r)) degree x := by
  letI := cohomologyModule R N M degree
  exact Submission.sheafCohomology_global_smul_eq_map M degree
    (twistGlobalBaseSection R N r) x

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma globalScalarHom_naturality {M P : (scheme R N).Modules}
    (g : M ⟶ P) (r : R) :
    Submission.sheafCohomologyGlobalScalarHom M
        (twistGlobalBaseSection R N r) ≫
      (SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map g =
    (SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map g ≫
      Submission.sheafCohomologyGlobalScalarHom P
        (twistGlobalBaseSection R N r) := by
  change (Submission.sheafCohomologyGlobalScalarRingHom M
      (twistGlobalBaseSection R N r)).asHom ≫
        (SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map g =
    (SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map g ≫
      (Submission.sheafCohomologyGlobalScalarRingHom P
        (twistGlobalBaseSection R N r)).asHom
  rw [← moduleGlobalScalarHom_toSheaf, ← moduleGlobalScalarHom_toSheaf]
  rw [← (SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map_comp]
  rw [moduleGlobalScalarHom_naturality]
  rw [(SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def cohomologyMapLinear
    {M P : (scheme R N).Modules} (g : M ⟶ P) (degree : ℕ) :
    letI := cohomologyModule R N M degree
    letI := cohomologyModule R N P degree
    M.sheaf.H degree →ₗ[R] P.sheaf.H degree := by
  letI := cohomologyModule R N M degree
  letI := cohomologyModule R N P degree
  refine
    { Sheaf.H.map ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map g) degree with
      map_smul' := ?_ }
  intro r x
  rw [cohomology_smul_eq_map, cohomology_smul_eq_map]
  change Sheaf.H.map
      ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map g) degree
        (Sheaf.H.map
          (Submission.sheafCohomologyGlobalScalarHom M
            (twistGlobalBaseSection R N r)) degree x) =
    Sheaf.H.map
      (Submission.sheafCohomologyGlobalScalarHom P
        (twistGlobalBaseSection R N r)) degree
      (Sheaf.H.map
        ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map g) degree x)
  rw [← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply]
  congr 2
  exact globalScalarHom_naturality R N g r

noncomputable def kernelSheafShortComplex
    {M P : (scheme R N).Modules} (f : M ⟶ P) :
    ShortComplex (Sheaf (Opens.grothendieckTopology (scheme R N))
      AddCommGrpCat) := by
  let F := SheafOfModules.toSheaf (scheme R N).ringCatSheaf
  letI : F.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive F
  exact ShortComplex.mk (F.map (kernel.ι f)) (F.map f) (by
    calc
      F.map (kernel.ι f) ≫ F.map f = F.map (kernel.ι f ≫ f) :=
        (F.map_comp _ _).symm
      _ = F.map 0 := congrArg F.map (kernel.condition f)
      _ = 0 := F.map_zero _ _)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem kernelSheafShortExact
    {M P : (scheme R N).Modules} (f : M ⟶ P) [Epi f] :
    (kernelSheafShortComplex R N f).ShortExact := by
  let F := SheafOfModules.toSheaf (scheme R N).ringCatSheaf
  letI : F.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive F
  letI : PreservesFiniteLimits F := by
    dsimp [F]
    infer_instance
  letI : Epi (F.map f) := toSheaf_map_epi R N f
  let K := KernelFork.ofι (kernel.ι f) (kernel.condition f)
  have hK : IsLimit (K.map F) := K.mapIsLimit (kernelIsKernel f) F
  apply ShortComplex.ShortExact.mk'
  · exact ShortComplex.exact_of_f_is_kernel _ hK
  · dsimp [kernelSheafShortComplex]
    infer_instance
  · dsimp [kernelSheafShortComplex]
    infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def kernelConnectingLinearMap
    {M P : (scheme R N).Modules} (f : M ⟶ P) [Epi f] (degree : ℕ) :
    letI := cohomologyModule R N P degree
    letI := cohomologyModule R N (kernel f) (degree + 1)
    P.sheaf.H degree →ₗ[R] (kernel f).sheaf.H (degree + 1) := by
  letI := cohomologyModule R N P degree
  letI := cohomologyModule R N (kernel f) (degree + 1)
  let S := kernelSheafShortComplex R N f
  let hS := kernelSheafShortExact R N f
  let X := (constantSheaf (Opens.grothendieckTopology (scheme R N))
    AddCommGrpCat).obj (AddCommGrpCat.of (ULift ℤ))
  let δ : P.sheaf.H degree →+
      (kernel f).sheaf.H (degree + 1) := by
    simpa [S, kernelSheafShortComplex] using
      hS.extClass.postcomp X (rfl : degree + 1 = degree + 1)
  refine
    { δ with
      map_smul' := ?_ }
  intro r x
  rw [cohomology_smul_eq_map, cohomology_smul_eq_map]
  let φ : S ⟶ S := ShortComplex.homMk
    (Submission.sheafCohomologyGlobalScalarHom (kernel f)
      (twistGlobalBaseSection R N r))
    (Submission.sheafCohomologyGlobalScalarHom M
      (twistGlobalBaseSection R N r))
    (Submission.sheafCohomologyGlobalScalarHom P
      (twistGlobalBaseSection R N r))
    (globalScalarHom_naturality R N (kernel.ι f) r)
    (globalScalarHom_naturality R N f r)
  change (Sheaf.H.map φ.τ₃ degree x).comp hS.extClass rfl =
    Sheaf.H.map φ.τ₁ (degree + 1) (x.comp hS.extClass rfl)
  simp only [Sheaf.H.map_apply]
  rw [Abelian.Ext.comp_assoc_of_second_deg_zero,
    Abelian.Ext.comp_assoc_of_third_deg_zero,
    ← hS.extClass_naturality hS φ]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem kernel_cohomology_exact
    {M P : (scheme R N).Modules} (f : M ⟶ P) [Epi f] (degree : ℕ) :
    letI := cohomologyModule R N M degree
    letI := cohomologyModule R N P degree
    letI := cohomologyModule R N (kernel f) (degree + 1)
    Function.Exact (cohomologyMapLinear R N f degree)
      (kernelConnectingLinearMap R N f degree) := by
  letI := cohomologyModule R N M degree
  letI := cohomologyModule R N P degree
  letI := cohomologyModule R N (kernel f) (degree + 1)
  let S := kernelSheafShortComplex R N f
  let hS := kernelSheafShortExact R N f
  let X := (constantSheaf (Opens.grothendieckTopology (scheme R N))
    AddCommGrpCat).obj (AddCommGrpCat.of (ULift ℤ))
  have h := Abelian.Ext.covariant_sequence_exact₃'
    X hS degree (degree + 1) rfl
  rw [ShortComplex.ab_exact_iff_function_exact] at h
  change Function.Exact
    ((Abelian.Ext.mk₀
      ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map f)).postcomp
        X (add_zero degree))
    (hS.extClass.postcomp X (rfl : degree + 1 = degree + 1))
  exact h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def cohomologyFunctorModule (degree : ℕ) :
    (scheme R N).Modules ⥤ ModuleCat R where
  obj M := by
    letI := cohomologyModule R N M degree
    exact ModuleCat.of R (M.sheaf.H degree)
  map {M P} g := by
    letI := cohomologyModule R N M degree
    letI := cohomologyModule R N P degree
    exact ModuleCat.ofHom (cohomologyMapLinear R N g degree)
  map_id M := by
    letI := cohomologyModule R N M degree
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change Sheaf.H.map (𝟙 M.sheaf) degree x = x
    exact Sheaf.H.map_id_apply x
  map_comp {M P Q} g h := by
    letI := cohomologyModule R N M degree
    letI := cohomologyModule R N P degree
    letI := cohomologyModule R N Q degree
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change Sheaf.H.map
        ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map g ≫
          (SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map h) degree x =
      Sheaf.H.map
        ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map h) degree
        (Sheaf.H.map
          ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map g) degree x)
    exact Sheaf.H.map_comp_apply _ _ x

instance cohomologyFunctorModule_additive (degree : ℕ) :
    (cohomologyFunctorModule R N degree).Additive where
  map_add := by
    intro M P f g
    letI := cohomologyModule R N M degree
    letI := cohomologyModule R N P degree
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change Sheaf.H.map
        ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map f +
          (SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map g) degree x =
      Sheaf.H.map
          ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map f) degree x +
        Sheaf.H.map
          ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map g) degree x
    exact Sheaf.H.map_add_apply _ _ x

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem finite_twistCohomology_base [IsNoetherianRing R]
    (d : ℤ) (degree : ℕ) :
    letI := cohomologyModule R N (twist R N d) degree
    Module.Finite R ((twist R N d).sheaf.H degree) := by
  let V := (twist R N d).sheaf.H degree
  let old : Module R V := twistCohomologyModule R N d degree
  let new : Module R V := cohomologyModule R N (twist R N d) degree
  have hfinite : @Module.Finite R V _ _ old := by
    letI := old
    exact finite_twistCohomology R N d degree
  let oldLift : Module R (ULift.{1} V) := @ULift.module' R V _ _ old
  have hfiniteLift : @Module.Finite R (ULift.{1} V) _ _ oldLift :=
    @Module.Finite.ulift R V _ _ old hfinite
  let e : @LinearEquiv R R _ _ (RingHom.id R) (RingHom.id R) _ _
      (ULift.{1} V) V _ _ oldLift new :=
    { toFun := ULift.down
      invFun := ULift.up
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro r x
        have hold : @SMul.smul R V old.toSMul r x.down =
            Sheaf.H.map
              (Submission.sheafCohomologyGlobalScalarHom (twist R N d)
                (twistGlobalBaseSection R N r)) degree x.down := by
          letI := old
          exact twistCohomology_smul_eq_globalMap R N d degree r x.down
        have hnew : @SMul.smul R V new.toSMul r x.down =
            Sheaf.H.map
              (Submission.sheafCohomologyGlobalScalarHom (twist R N d)
                (twistGlobalBaseSection R N r)) degree x.down := by
          letI := new
          exact cohomology_smul_eq_map R N (twist R N d) degree r x.down
        exact hold.trans hnew.symm }
  exact @Module.Finite.equiv R (ULift V) V _ _ oldLift _ new hfiniteLift e

variable {ι : Type} [Finite ι]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def twistSumCohomologyLinearEquiv
    (d : ι → ℤ) (degree : ℕ) :
    letI := cohomologyModule R N (twistSum R N d) degree
    letI (i : ι) := cohomologyModule R N (twist R N (d i)) degree
    (twistSum R N d).sheaf.H degree ≃ₗ[R]
      ((i : ι) → (twist R N (d i)).sheaf.H degree) := by
  letI := cohomologyModule R N (twistSum R N d) degree
  letI (i : ι) := cohomologyModule R N (twist R N (d i)) degree
  let F := cohomologyFunctorModule R N degree
  let T := fun i : ι => twist R N (d i)
  let e : F.obj (∐ T) ≅ ModuleCat.of R ((i : ι) → F.obj (T i)) :=
    PreservesCoproduct.iso F T ≪≫
      (biproduct.isoCoproduct (fun i => F.obj (T i))).symm ≪≫
      ModuleCat.biproductIsoPi (fun i => F.obj (T i))
  exact e.toLinearEquiv

theorem finite_twistSumCohomology [IsNoetherianRing R]
    (d : ι → ℤ) (degree : ℕ) :
    letI := cohomologyModule R N (twistSum R N d) degree
    Module.Finite R ((twistSum R N d).sheaf.H degree) := by
  letI := cohomologyModule R N (twistSum R N d) degree
  letI (i : ι) := cohomologyModule R N (twist R N (d i)) degree
  letI (i : ι) : Module.Finite R ((twist R N (d i)).sheaf.H degree) :=
    finite_twistCohomology_base R N (d i) degree
  letI : Module.Finite R ((i : ι) → (twist R N (d i)).sheaf.H degree) :=
    inferInstance
  exact Module.Finite.equiv (twistSumCohomologyLinearEquiv R N d degree).symm

theorem finite_cohomology_of_vanishing [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsQuasicoherent]
    (degree : ℕ) (hdegree : N < degree) :
    letI := cohomologyModule R N M degree
    Module.Finite R (M.sheaf.H degree) := by
  letI := cohomologyModule R N M degree
  have hzero := vanishing_above_dimension R N M degree hdegree
  rw [AddCommGrpCat.isZero_iff_subsingleton] at hzero
  letI : Subsingleton (M.sheaf.H degree) := hzero
  letI : Finite (M.sheaf.H degree) := Finite.of_subsingleton
  exact Module.Finite.of_finite

set_option maxHeartbeats 2000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem finite_cohomology [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (degree : ℕ) :
    letI := cohomologyModule R N M degree
    Module.Finite R (M.sheaf.H degree) := by
  let motive : ℕ → Prop := fun n =>
    ∀ (P : (scheme R N).Modules), P.IsFinitePresentation →
      @Module.Finite R (P.sheaf.H n) _ _ (cohomologyModule R N P n)
  have hbase : motive (N + 1) := by
    intro P hP
    letI : P.IsFinitePresentation := hP
    exact finite_cohomology_of_vanishing R N P (N + 1) (by omega)
  have hstep : ∀ k, k < N + 1 → motive (k + 1) → motive k := by
    intro k hk ih P hP
    letI : P.IsFinitePresentation := hP
    obtain ⟨m, d, f, hf⟩ := exists_epi_sum_twists R N P
    letI : Epi f := hf
    have hK : (kernel f).IsFinitePresentation :=
      coherent_kernel_sum_twists R N d P f
    letI : (kernel f).IsFinitePresentation := hK
    letI := cohomologyModule R N (twistSum R N d) k
    letI := cohomologyModule R N P k
    letI := cohomologyModule R N (kernel f) (k + 1)
    letI : Module.Finite R ((twistSum R N d).sheaf.H k) :=
      finite_twistSumCohomology R N d k
    letI : Module.Finite R ((kernel f).sheaf.H (k + 1)) := ih (kernel f) hK
    exact finite_of_exact_neighbors
      (cohomologyMapLinear R N f k)
      (kernelConnectingLinearMap R N f k)
      (kernel_cohomology_exact R N f k)
  by_cases hdegree : degree ≤ N + 1
  · have h : motive degree := Nat.decreasingInduction'
      (m := degree) (n := N + 1)
      (fun k hk _ ih => hstep k hk ih) hdegree hbase
    exact h M inferInstance
  · exact finite_cohomology_of_vanishing R N M degree (by omega)

noncomputable abbrev topLocalCohomologyModule
    (M : (scheme R N).Modules) (degree : ℕ) :
    Module R ((M.sheaf.over
      (toSpec R N ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens))).H degree) := by
  letI := Submission.HigherDirectImage.localCohomologyModule
    (toSpec R N) M degree ⊤
  exact Module.compHom _ (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

noncomputable abbrev principalOpenCohomologyModule
    (M : (scheme R N).Modules) (r : R) (degree : ℕ) :
    Module (Localization.Away r)
      ((M.sheaf.over
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)).H degree) := by
  letI := Submission.HigherDirectImage.localCohomologyModule
    (toSpec R N) M degree (basePrincipalOpen R r)
  exact Module.compHom _ (basePrincipalOpenSectionsRingHom R r)

noncomputable abbrev topHPrimeCohomologyModule
    (M : (scheme R N).Modules) (degree : ℕ) :
    Module R (M.sheaf.H' degree
      (toSpec R N ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens))) := by
  letI := Submission.HigherDirectImage.cohomologyPresheafModule
    (toSpec R N) M degree ⊤
  exact Module.compHom _ (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

noncomputable abbrev principalHPrimeCohomologyModule
    (M : (scheme R N).Modules) (r : R) (degree : ℕ) :
    Module (Localization.Away r)
      (M.sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) := by
  letI := Submission.HigherDirectImage.cohomologyPresheafModule
    (toSpec R N) M degree (basePrincipalOpen R r)
  exact Module.compHom _ (basePrincipalOpenSectionsRingHom R r)

noncomputable abbrev principalHPrimeCohomologyBaseModule
    (M : (scheme R N).Modules) (r : R) (degree : ℕ) :
    Module R (M.sheaf.H' degree
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) := by
  letI := principalHPrimeCohomologyModule R N M r degree
  exact Module.compHom _ (algebraMap R (Localization.Away r))

noncomputable def topCohomologyAddEquiv
    (M : (scheme R N).Modules) (degree : ℕ) :
    M.sheaf.H degree ≃+
      ((M.sheaf.over
        (toSpec R N ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens))).H degree) :=
  let hTop : toSpec R N ⁻¹ᵁ
      (⊤ : (Spec (CommRingCat.of R)).Opens) = (⊤ : (scheme R N).Opens) := by
    simp
  let P := Sheaf.cohomologyPresheafFunctor
    (Opens.grothendieckTopology (scheme R N)) degree
  (Submission.SheafCohomology.hPrimeTopAddEquivH
      M.sheaf degree isTerminalTop).symm |>.trans
    (((P.obj M.sheaf).mapIso (eqToIso hTop).op
      ).addCommGroupIsoToAddEquiv) |>.trans
    (Submission.SheafCohomology.hPrimeAddEquivOver
      (Opens.grothendieckTopology (scheme R N)) M.sheaf degree
      (toSpec R N ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localScalarRingHom_top (M : (scheme R N).Modules) (r : R) :
    (Submission.HigherDirectImage.localScalarRingHom
        (toSpec R N) M ⊤
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)).asHom =
      ((Opens.grothendieckTopology (scheme R N)).overPullback
        AddCommGrpCat (toSpec R N ⁻¹ᵁ
          (⊤ : (Spec (CommRingCat.of R)).Opens))).map
        (Submission.sheafCohomologyGlobalScalarHom M
          (twistGlobalBaseSection R N r)) := by
  change (Submission.HigherDirectImage.localScalarRingHom
      (toSpec R N) M ⊤
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)).asHom =
    ((Opens.grothendieckTopology (scheme R N)).overPullback
      AddCommGrpCat (toSpec R N ⁻¹ᵁ
        (⊤ : (Spec (CommRingCat.of R)).Opens))).map
      ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map
        (moduleGlobalScalarHom M (twistGlobalBaseSection R N r)))
  have hf : (toSpec R N).appLE ⊤
      (toSpec R N ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)) le_rfl
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) =
      twistGlobalBaseSection R N r := by
    rw [(toSpec R N).appLE_eq_app]
    exact toSpec_appTop R N r
  apply Sheaf.hom_ext
  ext W x
  change ((M.smul
      ((scheme R N).presheaf.map W.unop.hom.op
        ((toSpec R N).appLE ⊤
          (toSpec R N ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)) le_rfl
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)))).asHom).hom x =
    ((M.smul
      ((scheme R N).presheaf.map W.unop.hom.op
        (twistGlobalBaseSection R N r))).asHom).hom x
  rw [hf]

set_option maxHeartbeats 5000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma topCohomologyAddEquiv_baseScalar
    (M : (scheme R N).Modules) (degree : ℕ) (r : R)
    (x : M.sheaf.H degree) :
    topCohomologyAddEquiv R N M degree
        (Sheaf.H.map
          (Submission.sheafCohomologyGlobalScalarHom M
            (twistGlobalBaseSection R N r)) degree x) =
      Sheaf.H.map
        ((Submission.HigherDirectImage.localScalarRingHom
          (toSpec R N) M ⊤
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)).asHom) degree
        (topCohomologyAddEquiv R N M degree x) := by
  let hTop : toSpec R N ⁻¹ᵁ
      (⊤ : (Spec (CommRingCat.of R)).Opens) = (⊤ : (scheme R N).Opens) := by
    simp
  let P := Sheaf.cohomologyPresheafFunctor
    (Opens.grothendieckTopology (scheme R N)) degree
  let g := Submission.sheafCohomologyGlobalScalarHom M
    (twistGlobalBaseSection R N r)
  let Etop := Submission.SheafCohomology.hPrimeTopAddEquivH
    M.sheaf degree isTerminalTop
  let Eres := ((P.obj M.sheaf).mapIso
    (eqToIso hTop).op).addCommGroupIsoToAddEquiv
  let Eover := Submission.SheafCohomology.hPrimeAddEquivOver
    (Opens.grothendieckTopology (scheme R N)) M.sheaf degree
    (toSpec R N ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens))
  change Eover (Eres (Etop.symm (Sheaf.H.map g degree x))) =
    Sheaf.H.map
      ((Submission.HigherDirectImage.localScalarRingHom
        (toSpec R N) M ⊤
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)).asHom) degree
      (Eover (Eres (Etop.symm x)))
  have htop := Submission.SheafCohomology.hPrimeTopAddEquivH_naturality
    g degree isTerminalTop (Etop.symm x)
  change Etop (((P.map g).app (.op ⊤)) (Etop.symm x)) =
    Sheaf.H.map g degree (Etop (Etop.symm x)) at htop
  rw [Etop.apply_symm_apply] at htop
  have htop' : Etop.symm (Sheaf.H.map g degree x) =
      ((P.map g).app (.op ⊤)) (Etop.symm x) := by
    apply Etop.injective
    rw [Etop.apply_symm_apply]
    exact htop.symm
  have hres : Eres (((P.map g).app (.op ⊤)) (Etop.symm x)) =
      ((P.map g).app (.op (toSpec R N ⁻¹ᵁ
        (⊤ : (Spec (CommRingCat.of R)).Opens))))
        (Eres (Etop.symm x)) := by
    have hn := (P.map g).naturality (eqToIso hTop).op.hom
    exact (ConcreteCategory.congr_hom hn (Etop.symm x)).symm
  rw [htop', hres]
  rw [Submission.SheafCohomology.hPrimeAddEquivOver_naturality]
  rw [localScalarRingHom_top]

set_option maxHeartbeats 5000000 in
theorem topCohomologyAddEquiv_smul
    (M : (scheme R N).Modules) (degree : ℕ) (r : R)
    (x : M.sheaf.H degree) :
    letI := cohomologyModule R N M degree
    letI := topLocalCohomologyModule R N M degree
    topCohomologyAddEquiv R N M degree (r • x) =
      r • topCohomologyAddEquiv R N M degree x := by
  letI := cohomologyModule R N M degree
  letI := topLocalCohomologyModule R N M degree
  rw [cohomology_smul_eq_map]
  rw [topCohomologyAddEquiv_baseScalar]
  exact (Submission.HigherDirectImage.localCohomology_smul_eq_map
    (toSpec R N) M degree ⊤
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)
    (topCohomologyAddEquiv R N M degree x)).symm

noncomputable def topCohomologyLinearEquiv
    (M : (scheme R N).Modules) (degree : ℕ) :
    letI := cohomologyModule R N M degree
    letI := topLocalCohomologyModule R N M degree
    M.sheaf.H degree ≃ₗ[R]
      ((M.sheaf.over
        (toSpec R N ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens))).H degree) := by
  letI := cohomologyModule R N M degree
  letI := topLocalCohomologyModule R N M degree
  exact (topCohomologyAddEquiv R N M degree).toLinearEquiv
    (topCohomologyAddEquiv_smul R N M degree)

noncomputable def globalToTopHPrimeLinearEquiv
    (M : (scheme R N).Modules) (degree : ℕ) :
    letI := cohomologyModule R N M degree
    letI := topHPrimeCohomologyModule R N M degree
    M.sheaf.H degree ≃ₗ[R]
      M.sheaf.H' degree
        (toSpec R N ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)) := by
  letI := cohomologyModule R N M degree
  letI := topLocalCohomologyModule R N M degree
  letI := topHPrimeCohomologyModule R N M degree
  let e := Submission.SheafCohomology.hPrimeAddEquivOver
    (Opens.grothendieckTopology (scheme R N)) M.sheaf degree
    (toSpec R N ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens))
  exact (topCohomologyLinearEquiv R N M degree).trans
    (e.linearEquiv R).symm

noncomputable def basePrincipalRestrictionLinearMap
    (M : (scheme R N).Modules) (r : R) (degree : ℕ) :
    letI := topHPrimeCohomologyModule R N M degree
    letI := principalHPrimeCohomologyModule R N M r degree
    letI := principalHPrimeCohomologyBaseModule R N M r degree
    M.sheaf.H' degree
        (toSpec R N ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)) →ₗ[R]
      M.sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) := by
  letI := Submission.HigherDirectImage.cohomologyPresheafModule
    (toSpec R N) M degree ⊤
  letI := Submission.HigherDirectImage.cohomologyPresheafModule
    (toSpec R N) M degree (basePrincipalOpen R r)
  letI := topHPrimeCohomologyModule R N M degree
  letI := principalHPrimeCohomologyModule R N M r degree
  letI := principalHPrimeCohomologyBaseModule R N M r degree
  let h : basePrincipalOpen R r ≤ (⊤ : (Spec (CommRingCat.of R)).Opens) := le_top
  refine
    { toAddHom := ((M.sheaf.cohomologyPresheaf degree).map
        ((Opens.map (toSpec R N).base).map (homOfLE h)).op).hom
      map_smul' := ?_ }
  intro a x
  have hs := Submission.HigherDirectImage.cohomologyPresheaf_map_smul
    (toSpec R N) M degree h
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a) x
  change (M.sheaf.cohomologyPresheaf degree).map
      ((Opens.map (toSpec R N).base).map (homOfLE h)).op
        (((Scheme.ΓSpecIso (CommRingCat.of R)).inv a) • x) =
    (basePrincipalOpenSectionsRingHom R r
      (algebraMap R (Localization.Away r) a)) •
      (M.sheaf.cohomologyPresheaf degree).map
        ((Opens.map (toSpec R N).base).map (homOfLE h)).op x
  rw [basePrincipalOpenSectionsRingHom_algebraMap]
  exact hs

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
noncomputable def cohomologyLocalizationUnitLinearMap
    (M : (scheme R N).Modules) (r : R) (degree : ℕ) :
    letI := cohomologyModule R N M degree
    letI := principalHPrimeCohomologyModule R N M r degree
    letI := principalHPrimeCohomologyBaseModule R N M r degree
    M.sheaf.H degree →ₗ[R]
      M.sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) := by
  letI := cohomologyModule R N M degree
  letI := topHPrimeCohomologyModule R N M degree
  letI := principalHPrimeCohomologyModule R N M r degree
  letI := principalHPrimeCohomologyBaseModule R N M r degree
  exact (basePrincipalRestrictionLinearMap R N M r degree).comp
    (globalToTopHPrimeLinearEquiv R N M degree).toLinearMap

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
noncomputable def cohomologyBaseChangeLinearMap
    (M : (scheme R N).Modules) (r : R) (degree : ℕ) :
    letI := cohomologyModule R N M degree
    letI := principalHPrimeCohomologyModule R N M r degree
    letI := principalHPrimeCohomologyBaseModule R N M r degree
    Localization.Away r ⊗[R] M.sheaf.H degree →ₗ[Localization.Away r]
      M.sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) := by
  letI := cohomologyModule R N M degree
  letI := principalHPrimeCohomologyModule R N M r degree
  letI := principalHPrimeCohomologyBaseModule R N M r degree
  letI : IsScalarTower R (Localization.Away r)
      (M.sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) := by
    apply IsScalarTower.of_algebraMap_smul
    intros
    rfl
  exact LinearMap.liftBaseChange (Localization.Away r)
    (cohomologyLocalizationUnitLinearMap R N M r degree)

end

end Submission.ProjectiveSpace
