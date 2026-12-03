import Submission.Obl.hs304_compact_source_germ_calculus.Support
import Submission.Lib.HS304TestTopology.OpenExtension
import Submission.Lib.HS304DerivedSheaves.DerivedAcyclicComposition
import Submission.Lib.HS304DerivedSheaves.DerivedAdjunction
import Mathlib.CategoryTheory.Adjunction.Triple
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.Geometry.RingedSpace.Stalks

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# Extension by zero and the restriction of maps out of supported objects

For an open embedding `j : Y ⟶ X` of topological spaces we use the actual naive
open restriction of real sheaves and the accepted extension by zero
(`HS304TestTopology.openExtensionByZero`, left adjoint to it), and their chosen
bounded-below derived functors. We prove:

* the unit of extension by zero is invertible (sheaf level, via the adjoint triple
  `j_! ⊣ j^* ⊣ j_*`, and then on derived categories);
* extension by zero has vanishing stalks off the image of `j`;
* derived restriction kills `A` exactly when the cohomology stalks of `A` vanish on
  the image of `j`;
* **extension lemma**: if `A` is supported in a set `S ⊆ range j`, then restriction
  `Hom(A, B) → Hom(A|_Y, B|_Y)` is bijective for every `B`.
-/

namespace Submission.Obl.hs304_compact_source_germ_calculus

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt
open scoped ZeroObject
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance extensionDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

variable {X Y : TopCat.{0}} (j : Y ⟶ X) (hj : IsOpenEmbedding j)

/-- Naive open restriction of real sheaves. -/
abbrev restrictionSh : RealSheaf X ⥤ RealSheaf Y := hj.sheafPullback (ModuleCat.{0} ℝ)

/-- Extension by zero of real sheaves (accepted lib construction). -/
abbrev extensionSh : RealSheaf Y ⥤ RealSheaf X :=
  Submission.Lib.HS304TestTopology.openExtensionByZero ℝ j hj

/-- Naive restriction is left adjoint to direct image. -/
def restrictionPushforwardAdjunction :
    restrictionSh j hj ⊣ TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) j :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℝ) j).ofNatIsoLeft
    (hj.sheafPullbackIso (ModuleCat.{0} ℝ))

/-- Restricting a direct image along an open embedding gives back the sheaf. -/
def pushforwardRestrictionIso :
    TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) j ⋙ restrictionSh j hj ≅ 𝟭 (RealSheaf Y) := by
  refine NatIso.ofComponents (fun G => ?_) ?_
  · refine (TopCat.Sheaf.forget (ModuleCat.{0} ℝ) Y).preimageIso ?_
    refine NatIso.ofComponents (fun V => G.obj.mapIso (eqToIso ?_)) ?_
    · exact congrArg Opposite.op (Opens.map_functor_eq' j hj V.unop)
    · intro V W f
      change G.obj.map _ ≫ G.obj.map _ = G.obj.map _ ≫ G.obj.map _
      rw [← G.obj.map_comp, ← G.obj.map_comp]
      congr 1
  · intro G G' φ
    apply (TopCat.Sheaf.forget (ModuleCat.{0} ℝ) Y).map_injective
    rw [Functor.map_comp, Functor.map_comp, Functor.preimageIso_hom, Functor.preimageIso_hom,
      Functor.map_preimage, Functor.map_preimage]
    refine NatTrans.ext (funext fun V => ?_)
    exact (φ.hom.naturality _).symm

/-- The adjoint triple extension by zero ⊣ restriction ⊣ direct image. -/
def restrictionTriple : Adjunction.Triple (extensionSh j hj) (restrictionSh j hj)
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) j) where
  adj₁ := Submission.Lib.HS304TestTopology.openExtensionRestrictionAdjunction ℝ j hj
  adj₂ := restrictionPushforwardAdjunction j hj

/-- Extension by zero along an open embedding is fully faithful: its unit is invertible. -/
theorem extensionSh_unit_isIso :
    IsIso (Submission.Lib.HS304TestTopology.openExtensionRestrictionAdjunction ℝ j hj).unit := by
  have h := (restrictionTriple j hj).isIso_unit_iff_isIso_counit
  have : IsIso (restrictionPushforwardAdjunction j hj).counit :=
    (restrictionPushforwardAdjunction j hj).isIso_counit_of_iso (pushforwardRestrictionIso j hj)
  exact h.2 this

scoped instance restrictionShAdditive : (restrictionSh j hj).Additive := ⟨by intros; rfl⟩
scoped instance restrictionShExact : (restrictionSh j hj).PreservesHomology :=
  Submission.Lib.HS304TestTopology.openRestriction_exact ℝ j hj
scoped instance extensionShLeftAdjoint : (extensionSh j hj).IsLeftAdjoint :=
  (Submission.Lib.HS304TestTopology.openExtensionRestrictionAdjunction ℝ j hj).isLeftAdjoint
scoped instance extensionShFiniteLimits : PreservesFiniteLimits (extensionSh j hj) :=
  Submission.Lib.HS304TestTopology.openExtensionByZero_preservesFiniteLimits ℝ j hj
scoped instance extensionShAdditive : (extensionSh j hj).Additive :=
  Functor.additive_of_preserves_binary_products _
scoped instance extensionShExact : (extensionSh j hj).PreservesHomology :=
  Submission.Lib.HS304TestTopology.openExtensionByZero_exact ℝ j hj
scoped instance extensionRestrictionAdditive : (extensionSh j hj ⋙ restrictionSh j hj).Additive :=
  ⟨by intros; simp⟩

/-- Derived open restriction (exact, hence computed degreewise). -/
abbrev derivedRestriction : Ambient X ⥤ Ambient Y := (restrictionSh j hj).rightDerivedFunctorPlus

/-- Derived extension by zero (exact, hence computed degreewise). -/
abbrev derivedExtension : Ambient Y ⥤ Ambient X := (extensionSh j hj).rightDerivedFunctorPlus

/-- The derived adjunction `j_! ⊣ j^*`. -/
def derivedExtensionAdjunction : derivedExtension j hj ⊣ derivedRestriction j hj :=
  Submission.Lib.HS304DerivedSheaves.exactDerivedAdjunction
    (Submission.Lib.HS304TestTopology.openExtensionRestrictionAdjunction ℝ j hj)

/-- Derived restriction after derived extension by zero is the identity. -/
def derivedExtensionRestrictionIso : derivedExtension j hj ⋙ derivedRestriction j hj ≅
    𝟭 (Ambient Y) := by
  haveI := extensionSh_unit_isIso j hj
  exact (Submission.Lib.HS304DerivedSheaves.derivedCompositionIsoOfExactRight _ _).symm ≪≫
    Submission.Lib.HS304DerivedSheaves.derivedPlusNatIso (F₂ := 𝟭 (RealSheaf Y))
      ((asIso (Submission.Lib.HS304TestTopology.openExtensionRestrictionAdjunction ℝ j hj).unit).symm :
        extensionSh j hj ⋙ restrictionSh j hj ≅ 𝟭 (RealSheaf Y)) ≪≫
    Submission.Lib.HS304DerivedSheaves.derivedIdentityIso (RealSheaf Y)

theorem derivedExtension_unit_isIso : IsIso (derivedExtensionAdjunction j hj).unit :=
  (derivedExtensionAdjunction j hj).isIso_unit_of_iso (derivedExtensionRestrictionIso j hj)

/-- Sections of the presheaf extension by zero over an open set not contained in
the image vanish: the indexing category is empty. -/
theorem lan_isZero_of_not_subset (P : (Opens Y)ᵒᵖ ⥤ ModuleCat.{0} ℝ) (U : Opens X)
    (hU : ¬ (U : Set X) ⊆ Set.range j) :
    IsZero ((hj.functor.op.lan.obj P).obj (Opposite.op U)) := by
  have e := (lanEvaluationIsoColim (ModuleCat.{0} ℝ) hj.functor.op (Opposite.op U)).app P
  refine IsZero.of_iso ?_ e
  have hempty : IsEmpty (CostructuredArrow hj.functor.op (Opposite.op U)) := by
    constructor
    intro a
    apply hU
    intro x hx
    obtain ⟨y, _, rfl⟩ := a.hom.unop.le hx
    exact ⟨y, rfl⟩
  rw [IsZero.iff_id_eq_zero]
  apply colimit.hom_ext
  intro a
  exact (hempty.false a).elim

/-- Extension by zero has zero stalks off the image. -/
theorem extensionSh_stalk_isZero (G : RealSheaf Y) (x : X) (hx : x ∉ Set.range j) :
    IsZero (sheafStalk X ((extensionSh j hj).obj G) x) := by
  let P : (Opens X)ᵒᵖ ⥤ ModuleCat.{0} ℝ := hj.functor.op.lan.obj G.obj
  have hP : IsZero ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).obj P) := by
    rw [IsZero.iff_id_eq_zero]
    apply colimit.hom_ext
    intro U
    apply IsZero.eq_of_src
    apply lan_isZero_of_not_subset j hj
    intro h
    exact hx (h U.unop.2)
  have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{0} ℝ) P
  exact hP.of_iso (asIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).map
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P))).symm

/-- Stalks of a naive open restriction are the stalks at the image points. -/
def restrictionSh_stalkIso (G : RealSheaf X) (y : Y) :
    sheafStalk Y ((restrictionSh j hj).obj G) y ≅ sheafStalk X G (j y) :=
  (AlgebraicGeometry.PresheafedSpace.mk X G.obj).restrictStalkIso hj y

/-- Derived restriction kills an object exactly when its cohomology stalks
vanish at the image points. -/
theorem isZero_derivedRestriction_iff (A : Ambient X) :
    IsZero ((derivedRestriction j hj).obj A) ↔ ∀ (y : Y) (r : ℤ), StalkZero X A (j y) r := by
  rw [plus_isZero_iff]
  constructor
  · intro h y r
    have h1 : IsZero ((restrictionSh j hj).obj (cohomologySheaf X A r)) :=
      (h r).of_iso (exactDerivedHomologyIso (restrictionSh j hj) A r).symm
    exact ((sheaf_isZero_iff _).1 h1 y).of_iso (restrictionSh_stalkIso j hj _ y).symm
  · intro h r
    refine IsZero.of_iso ?_ (exactDerivedHomologyIso (restrictionSh j hj) A r)
    rw [sheaf_isZero_iff]
    intro y
    exact IsZero.of_iso (h y r) (restrictionSh_stalkIso j hj _ y)

/-- A cohomology stalk of a derived restriction is the stalk at the image point. -/
theorem stalkZero_derivedRestriction_iff (A : Ambient X) (y : Y) (r : ℤ) :
    StalkZero Y ((derivedRestriction j hj).obj A) y r ↔ StalkZero X A (j y) r := by
  have e : sheafStalk Y (cohomologySheaf Y ((derivedRestriction j hj).obj A) r) y ≅
      sheafStalk X (cohomologySheaf X A r) (j y) :=
    (TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) y).mapIso
      ((TopCat.Sheaf.forget (ModuleCat ℝ) Y).mapIso
        (exactDerivedHomologyIso (restrictionSh j hj) A r)) ≪≫
    restrictionSh_stalkIso j hj _ y
  exact ⟨fun h => IsZero.of_iso h e.symm, fun h => IsZero.of_iso h e⟩

/-- Derived restriction inverts a morphism exactly when the cone has vanishing
cohomology stalks at the image points. -/
theorem isIso_derivedRestriction_map_iff (T : Triangle (Ambient X))
    (hT : T ∈ distTriang (Ambient X)) :
    IsIso ((derivedRestriction j hj).map T.mor₁) ↔
      ∀ (y : Y) (r : ℤ), StalkZero X T.obj₃ (j y) r := by
  rw [← isZero_derivedRestriction_iff]
  exact (Triangle.isZero₃_iff_isIso₁ _ ((derivedRestriction j hj).map_distinguished _ hT)).symm

theorem stalkZero_derivedExtension (B : Ambient Y) (x : X) (hx : x ∉ Set.range j) (r : ℤ) :
    StalkZero X ((derivedExtension j hj).obj B) x r := by
  unfold StalkZero cohomologySheaf
  refine IsZero.of_iso (extensionSh_stalk_isZero j hj (cohomologySheaf Y B r) x hx) ?_
  exact (TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x).mapIso
    ((TopCat.Sheaf.forget (ModuleCat ℝ) X).mapIso (exactDerivedHomologyIso (extensionSh j hj) B r))

theorem derivedRestriction_map_counit_isIso (A : Ambient X) :
    IsIso ((derivedRestriction j hj).map ((derivedExtensionAdjunction j hj).counit.app A)) := by
  have := derivedExtension_unit_isIso j hj
  have h := (derivedExtensionAdjunction j hj).right_triangle_components A
  have : IsIso ((derivedExtensionAdjunction j hj).unit.app ((derivedRestriction j hj).obj A) ≫
      (derivedRestriction j hj).map ((derivedExtensionAdjunction j hj).counit.app A)) := by
    rw [h]; exact IsIso.id _
  exact IsIso.of_isIso_comp_left ((derivedExtensionAdjunction j hj).unit.app
    ((derivedRestriction j hj).obj A)) _

/-- An object supported inside the open image is extended by zero from it. -/
theorem counit_isIso_of_supportedIn (A : Ambient X) (S : Set X) (hSj : S ⊆ Set.range j)
    (hA : SupportedIn X A S) :
    IsIso ((derivedExtensionAdjunction j hj).counit.app A) := by
  obtain ⟨Cn, g, h, hT⟩ :=
    distinguished_cocone_triangle ((derivedExtensionAdjunction j hj).counit.app A)
  have hC : IsZero Cn := by
    rw [ambient_isZero_iff]
    intro x r
    by_cases hx : x ∈ Set.range j
    · obtain ⟨y, rfl⟩ := hx
      have hmap := (derivedRestriction j hj).map_distinguished _ hT
      have := derivedRestriction_map_counit_isIso j hj A
      have hz : IsZero ((derivedRestriction j hj).obj Cn) :=
        (Triangle.isZero₃_iff_isIso₁ _ hmap).2 this
      exact (isZero_derivedRestriction_iff j hj Cn).1 hz y r
    · have hxS : x ∉ S := fun h => hx (hSj h)
      exact stalkZero_of_distinguished₃ _ hT x r (stalkZero_derivedExtension j hj _ x hx _)
        (hA x hxS r)
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 hC

/-- **Extension lemma.** If `A` is supported in a subset of the open image of `j`,
derived restriction is bijective on morphisms out of `A`. -/
theorem derivedRestriction_map_bijective (A B : Ambient X) (S : Set X) (hSj : S ⊆ Set.range j)
    (hA : SupportedIn X A S) :
    Function.Bijective (fun f : A ⟶ B => (derivedRestriction j hj).map f) := by
  have := counit_isIso_of_supportedIn j hj A S hSj hA
  let ε := (derivedExtensionAdjunction j hj).counit.app A
  have hcomp : (fun f : A ⟶ B => (derivedRestriction j hj).map f) =
      ((derivedExtensionAdjunction j hj).homEquiv ((derivedRestriction j hj).obj A) B) ∘
        (fun f => ε ≫ f) := by
    funext f
    simp only [Function.comp_apply, Adjunction.homEquiv_unit, Functor.map_comp, ε]
    rw [← Category.assoc, (derivedExtensionAdjunction j hj).right_triangle_components A,
      Category.id_comp]
  rw [hcomp]
  refine ((derivedExtensionAdjunction j hj).homEquiv _ _).bijective.comp ?_
  exact ⟨fun f g h => (cancel_epi ε).1 h, fun g => ⟨inv ε ≫ g, by simp⟩⟩

end

end Submission.Obl.hs304_compact_source_germ_calculus
