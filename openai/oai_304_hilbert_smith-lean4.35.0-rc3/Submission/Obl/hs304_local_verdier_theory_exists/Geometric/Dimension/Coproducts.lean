-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/Coproducts.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.Acyclic

/-!
# Cohomology and countable coproducts on compact spaces

Naturality of the connecting maps, exactness of coproducts of short exact sequences,
vanishing in negative degrees, and the comparison of the cohomology of a coproduct
with the direct sum of cohomologies (first for compact-extending families).
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Pretriangulated
open Submission.Lib.HS304SheafWitt

noncomputable section

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- A morphism of short exact sequences gives a morphism of the attached triangles. -/
def plusSingleTriangleMap {S₁ S₂ : ShortComplex C} (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)
    (φ : S₁ ⟶ S₂) : plusSingleTriangle h₁ ⟶ plusSingleTriangle h₂ where
  hom₁ := (DerivedCategory.Plus.singleFunctor C 0).map φ.τ₁
  hom₂ := (DerivedCategory.Plus.singleFunctor C 0).map φ.τ₂
  hom₃ := (DerivedCategory.Plus.singleFunctor C 0).map φ.τ₃
  comm₁ := by
    dsimp [plusSingleTriangle]
    rw [← Functor.map_comp, ← Functor.map_comp, φ.comm₁₂]
  comm₂ := by
    dsimp [plusSingleTriangle]
    rw [← Functor.map_comp, ← Functor.map_comp, φ.comm₂₃]
  comm₃ := by
    apply DerivedCategory.Plus.ι.map_injective
    have hm := (ShortComplex.ShortExact.singleTriangle.map h₁ h₂ φ).comm₃
    dsimp at hm
    have hnat₁ := (DerivedCategory.Plus.singleFunctorιIso C 0).hom.naturality φ.τ₁
    have hnat₃ := (DerivedCategory.Plus.singleFunctorιIso C 0).hom.naturality φ.τ₃
    dsimp at hnat₁ hnat₃
    simp only [plusSingleTriangle, Triangle.mk_mor₃, Functor.map_comp, Functor.map_preimage,
      Category.assoc]
    have k₁ : (DerivedCategory.Plus.singleFunctorιIso C 0).inv.app S₁.X₁ ≫
        DerivedCategory.Plus.ι.map ((DerivedCategory.Plus.singleFunctor C 0).map φ.τ₁) =
        (DerivedCategory.singleFunctor C 0).map φ.τ₁ ≫
          (DerivedCategory.Plus.singleFunctorιIso C 0).inv.app S₂.X₁ := by
      rw [← cancel_mono ((DerivedCategory.Plus.singleFunctorιIso C 0).hom.app S₂.X₁),
        Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
      erw [hnat₁]
      rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
    have hm' : h₁.singleδ ≫ (shiftFunctor (DerivedCategory C) 1).map
        ((DerivedCategory.singleFunctor C 0).map φ.τ₁) =
        (DerivedCategory.singleFunctor C 0).map φ.τ₃ ≫ h₂.singleδ := hm
    rw [← Functor.commShiftIso_inv_naturality, ← Functor.map_comp_assoc, k₁,
      Functor.map_comp_assoc, reassoc_of% hm']
    erw [reassoc_of% hnat₃]
    rfl

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

local instance dimDerivedChoice₄ (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

local instance derivedPushShift₄ {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).CommShift ℤ := by
  dsimp [derivedPush]; infer_instance

local instance derivedPushTriangulated₄ {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).IsTriangulated := by
  dsimp [derivedPush]; infer_instance

theorem ptStalk_comp_eq {A B B' D : RealSheaf pt} (f : A ⟶ B) (g : B ⟶ D) (f' : A ⟶ B')
    (g' : B' ⟶ D) (h : f ≫ g = f' ≫ g') (x : ptStalk.obj A) :
    ptStalk.map g (ptStalk.map f x) = ptStalk.map g' (ptStalk.map f' x) := by
  rw [← ConcreteCategory.comp_apply, ← ptStalk.map_comp, h, ptStalk.map_comp]
  rfl

variable {X : TopCat.{0}}

/-- The connecting maps are natural for morphisms of short exact sequences. -/
theorem Hδ_naturality {S₁ S₂ : ShortComplex (RealSheaf X)} (h₁ : S₁.ShortExact)
    (h₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂) (q q' : ℤ) (h : q + 1 = q') (x : (H q X).obj S₁.X₃) :
    Hδ h₂ q q' h ((H q X).map φ.τ₃ x) = (H q' X).map φ.τ₁ (Hδ h₁ q q' h x) := by
  have hn := (DerivedCategory.Plus.homologyFunctor (RealSheaf pt) 0).homologySequenceδ_naturality
    ((derivedPush (toPt X)).mapTriangle.map (plusSingleTriangleMap h₁ h₂ φ)) q q' h
  exact ptStalk_comp_eq _ _ _ _ hn x

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

variable {D : Type*} [Category* D] [Abelian D] [HasCoproducts.{0} D]
  [HasExactColimitsOfShape (Discrete ℕ) D]

/-- The coproduct of a sequence of short complexes. -/
def coprodSC (S : ℕ → ShortComplex D) : ShortComplex D :=
  ShortComplex.mk (Limits.Sigma.map (fun k => (S k).f)) (Limits.Sigma.map (fun k => (S k).g)) (by
    ext k
    simp)

/-- A coproduct of short exact sequences is short exact, coproducts being exact. -/
theorem coprodSC_shortExact (S : ℕ → ShortComplex D) (hS : ∀ k, (S k).ShortExact) :
    (coprodSC S).ShortExact := by
  let S' : ShortComplex (Discrete ℕ ⥤ D) :=
    ShortComplex.mk (Discrete.natTrans (F := Discrete.functor fun k => (S k).X₁)
        (G := Discrete.functor fun k => (S k).X₂) (fun k => (S k.as).f))
      (Discrete.natTrans (F := Discrete.functor fun k => (S k).X₂)
        (G := Discrete.functor fun k => (S k).X₃) (fun k => (S k.as).g)) (by ext k; simp)
  have hS' : S'.Exact := by
    rw [ShortComplex.exact_iff_isZero_homology, Functor.isZero_iff]
    intro k
    have hk : (S'.map ((evaluation (Discrete ℕ) D).obj k)).Exact := (hS k.as).exact
    rw [ShortComplex.exact_iff_isZero_homology] at hk
    exact hk.of_iso (S'.mapHomologyIso ((evaluation (Discrete ℕ) D).obj k)).symm
  have hexact := colim.exact_mapShortComplex hS' (colimit.isColimit _) (colimit.isColimit _)
    (colimit.isColimit _) (Limits.Sigma.map (fun k => (S k).f)) (Limits.Sigma.map (fun k => (S k).g))
    (fun k => by rcases k with ⟨k⟩; simp [S']) (fun k => by rcases k with ⟨k⟩; simp [S'])
  have hmono : Mono (coprodSC S).f := by
    have : ∀ k, Mono ((S k).f) := fun k => (hS k).mono_f
    dsimp [coprodSC]
    infer_instance
  have hepi : Epi (coprodSC S).g := by
    have : ∀ k, Epi ((S k).g) := fun k => (hS k).epi_g
    dsimp [coprodSC]
    infer_instance
  exact ⟨hexact⟩

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

theorem rightDerivedFunctorPlus_isGE {C E : Type*} [Category* C] [Category* E] [Abelian C]
    [Abelian E] [HasDerivedCategory C] [HasDerivedCategory E] [EnoughInjectives C]
    (F : C ⥤ E) [F.Additive] (A : DerivedCategory.Plus C) (n : ℤ) [A.IsGE n] :
    (F.rightDerivedFunctorPlus.obj A).IsGE n := by
  obtain ⟨L, hL, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso A n
  let K := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  have hK : (F.mapCochainComplexPlus.obj K).obj.IsStrictlyGE n := by
    have : K.obj.IsStrictlyGE n := by
      change CochainComplex.IsStrictlyGE
        (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj L.obj) n
      infer_instance
    change CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (.up ℤ)).obj K.obj) n
    infer_instance
  have e' : F.rightDerivedFunctorPlus.obj A ≅
      DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj K) :=
    F.rightDerivedFunctorPlus.mapIso e.symm ≪≫ (asIso (F.rightDerivedFunctorPlusUnit.app K)).symm
  have : (DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj K)).IsGE n := by
    rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
    have eQ := (DerivedCategory.Plus.QCompιIso E).app (F.mapCochainComplexPlus.obj K)
    have h2 : (DerivedCategory.Q.obj (F.mapCochainComplexPlus.obj K).obj).IsGE n := inferInstance
    have : DerivedCategory.TStructure.t.IsGE
        ((CochainComplex.Plus.ι E ⋙ DerivedCategory.Q).obj (F.mapCochainComplexPlus.obj K)) n := h2
    exact DerivedCategory.TStructure.t.isGE_of_iso eQ.symm n
  exact DerivedCategory.Plus.TStructure.t.isGE_of_iso e'.symm n

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
open Submission.Lib.HS304SheafCharacters

local instance dimDerivedChoice₅ (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

local instance pushAdditive₅ {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive := ⟨rfl⟩

variable {X : TopCat.{0}}

theorem isZero_H_neg (q : ℤ) (hq : q < 0) (F : RealSheaf X) : IsZero ((H q X).obj F) := by
  have : ((RΓ X).obj F).IsGE 0 :=
    rightDerivedFunctorPlus_isGE (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (toPt X))
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj F) 0
  exact ptStalk.map_isZero (DerivedCategory.Plus.isZero_homology_of_isGE _ 0 q hq)

/-- A colimit cocone of modules: the induced map from the direct sum is bijective. -/
theorem directSum_bijective_of_isColimit {Z : ℕ → ModuleCat.{0} ℝ}
    (c : Cocone (Discrete.functor Z)) (hc : IsColimit c) :
    Function.Bijective (DirectSum.toModule ℝ ℕ c.pt
      (fun i => ((c.ι.app ⟨i⟩).hom : Z i →ₗ[ℝ] c.pt))) := by
  let e := (ModuleCat.coproductCoconeIsColimit Z).coconePointUniqueUpToIso hc
  have he : ∀ x, e.hom x = DirectSum.toModule ℝ ℕ c.pt
      (fun i => ((c.ι.app ⟨i⟩).hom : Z i →ₗ[ℝ] c.pt)) x := by
    intro x
    rfl
  constructor
  · intro x y hxy
    apply (ConcreteCategory.bijective_of_isIso e.hom).1
    exact (he x).trans (hxy.trans (he y).symm)
  · intro y
    obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 y
    exact ⟨x, (he x).symm.trans hx⟩

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
open Submission.Lib.HS304SheafCharacters

local instance dimDerivedChoice₆ (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

local instance pushAdditive₆ {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive := ⟨rfl⟩

variable {X : TopCat.{0}}

/-- Derived global sections preserve countable coproducts on a compact Hausdorff space. -/
theorem rΓ_preservesCoproduct [CompactSpace X] [T2Space X] (F : ℕ → RealSheaf X) :
    PreservesColimit (Discrete.functor F) (RΓ X) := by
  have hcl : IsClosedMap (toPt X) := (toPt X).hom.continuous.isClosedMap
  have hfib : ∀ y : pt, IsCompact ((toPt X) ⁻¹' {y}) := fun _ => isCompact_univ.of_isClosed_subset
    (isClosed_singleton.preimage (toPt X).hom.continuous) (Set.subset_univ _)
  have h₁ : PreservesColimit (Discrete.functor F)
      (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0) :=
    derivedPlus_singleFunctor_preservesCoproduct F 0
  have h₂ := closed_compact_rightDerivedFunctorPlus_preserves_singleCoproduct (K := ℝ)
    (toPt X) hcl hfib F
  have h₂'' : PreservesColimit (Discrete.functor
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj ∘ F)) (derivedPush (toPt X)) := h₂
  have h₂' : PreservesColimit (Discrete.functor F ⋙ DerivedCategory.Plus.singleFunctor
      (RealSheaf X) 0) (derivedPush (toPt X)) :=
    preservesColimit_of_iso_diagram _ (Discrete.compNatIsoDiscrete F _).symm
  change PreservesColimit (Discrete.functor F)
    (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0 ⋙ derivedPush (toPt X))
  exact comp_preservesColimit _ _

/-- Degree-zero homology of single objects is the identity, in the bounded below category. -/
def plusSingleHomologyIso (C : Type*) [Category* C] [Abelian C] [HasDerivedCategory C] :
    DerivedCategory.Plus.singleFunctor C 0 ⋙ DerivedCategory.Plus.homologyFunctor C 0 ≅ 𝟭 C :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso C 0) _ ≪≫
    DerivedCategory.singleFunctorCompHomologyFunctorIso C 0

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
open Submission.Lib.HS304SheafCharacters

local instance dimDerivedChoice₇ (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

local instance pushAdditive₇ {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive := ⟨rfl⟩

/-- The functor `G ↦ H^q (single G)` on sheaves of the point preserves coproducts. -/
theorem homologyStalk_preserves_single (G : ℕ → RealSheaf pt) (q : ℤ) :
    PreservesColimit (Discrete.functor G ⋙ DerivedCategory.Plus.singleFunctor (RealSheaf pt) 0)
      (DerivedCategory.Plus.homologyFunctor (RealSheaf pt) q ⋙ ptStalk) := by
  let S := DerivedCategory.Plus.singleFunctor (RealSheaf pt) 0
  let K := DerivedCategory.Plus.homologyFunctor (RealSheaf pt) q ⋙ ptStalk
  have hS : PreservesColimit (Discrete.functor G) S := derivedPlus_singleFunctor_preservesCoproduct G 0
  have hSK : PreservesColimit (Discrete.functor G) (S ⋙ K) := by
    by_cases hq : q = 0
    · subst hq
      have e : S ⋙ K ≅ ptStalk :=
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (plusSingleHomologyIso (RealSheaf pt)) ptStalk ≪≫
          Functor.leftUnitor _
      have : PreservesColimit (Discrete.functor G) ptStalk := by
        have : ptStalk.IsLeftAdjoint := by dsimp [ptStalk]; infer_instance
        infer_instance
      exact preservesColimit_of_natIso _ e.symm
    · have hz : ∀ A, IsZero ((S ⋙ K).obj A) := fun A =>
        ptStalk.map_isZero (isZero_homology_single A q hq)
      constructor
      intro c hc
      refine ⟨⟨fun s => (hz c.pt).to_ s.pt, fun s j => (hz _).eq_of_src _ _,
        fun s m _ => (hz c.pt).eq_of_src _ _⟩⟩
  exact preservesColimit_of_preserves_colimit_cocone
    (isColimitOfPreserves S (colimit.isColimit (Discrete.functor G)))
    (isColimitOfPreserves (S ⋙ K) (colimit.isColimit (Discrete.functor G)))

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
open Submission.Lib.HS304SheafCharacters

local instance dimDerivedChoice₈ (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

local instance pushAdditive₈ {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive := ⟨rfl⟩

variable {X : TopCat.{0}}

theorem H_preserves_compactExtension [CompactSpace X] [T2Space X] (J : ℕ → RealSheaf X)
    (hJ : ∀ k, HasCompactSectionExtension (J k)) (q : ℤ) :
    PreservesColimit (Discrete.functor J) (H q X) := by
  have h₁ := rΓ_preservesCoproduct J
  let G : ℕ → RealSheaf pt := fun k => (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (toPt X)).obj (J k)
  let e : Discrete.functor J ⋙ RΓ X ≅
      Discrete.functor G ⋙ DerivedCategory.Plus.singleFunctor (RealSheaf pt) 0 :=
    Discrete.natIso (fun k => rΓIsoOfCompactExtension (J k.as) (hJ k.as))
  have h₂ : PreservesColimit (Discrete.functor J ⋙ RΓ X)
      (DerivedCategory.Plus.homologyFunctor (RealSheaf pt) q ⋙ ptStalk) :=
    have := homologyStalk_preserves_single G q
    preservesColimit_of_iso_diagram _ e.symm
  change PreservesColimit (Discrete.functor J)
    (RΓ X ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf pt) q ⋙ ptStalk)
  exact comp_preservesColimit _ _

/-- The comparison from the direct sum of cohomologies to the cohomology of the coproduct. -/
def copMap (q : ℤ) (F : ℕ → RealSheaf X) :
    (DirectSum ℕ fun k => (H q X).obj (F k)) →ₗ[ℝ] (H q X).obj (∐ F) :=
  DirectSum.toModule ℝ ℕ _ (fun k => ((H q X).map (Limits.Sigma.ι F k)).hom)

theorem copMap_of (q : ℤ) (F : ℕ → RealSheaf X) (k : ℕ) (x : (H q X).obj (F k)) :
    copMap q F (DirectSum.of (fun k => (H q X).obj (F k)) k x) =
      (H q X).map (Limits.Sigma.ι F k) x := by
  unfold copMap
  exact DirectSum.toModule_lof ℝ (M := fun k => ((H q X).obj (F k) : Type)) k x

theorem copMap_bijective_of_preserves (q : ℤ) (F : ℕ → RealSheaf X)
    [PreservesColimit (Discrete.functor F) (H q X)] : Function.Bijective (copMap q F) := by
  let K := Discrete.functor F ⋙ H q X
  let c := (H q X).mapCocone (colimit.cocone (Discrete.functor F))
  have hc : IsColimit c := isColimitOfPreserves (H q X) (colimit.isColimit _)
  let e : Discrete.functor (fun i => K.obj ⟨i⟩) ≅ K := Discrete.natIsoFunctor.symm
  have hc' := (IsColimit.precomposeHomEquiv e c).symm hc
  have := directSum_bijective_of_isColimit _ hc'
  exact this

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open DirectSum


namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.DimAlg

variable {M A B D : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, Module ℝ (A k)]
  [∀ k, AddCommGroup (B k)] [∀ k, Module ℝ (B k)] [∀ k, AddCommGroup (D k)] [∀ k, Module ℝ (D k)]
  {A' B' D' : Type} [AddCommGroup A'] [Module ℝ A'] [AddCommGroup B'] [Module ℝ B']
  [AddCommGroup D'] [Module ℝ D']

/-- Componentwise exactness of direct sums. -/
theorem lmap_exact (a : ∀ k, A k →ₗ[ℝ] B k) (b : ∀ k, B k →ₗ[ℝ] D k)
    (hex : ∀ k (y : B k), b k y = 0 → ∃ x, a k x = y) (y : ⨁ k, B k)
    (hy : DirectSum.lmap b y = 0) : ∃ x, DirectSum.lmap a x = y := by
  classical
  have hy' : ∀ k, b k (y k) = 0 := fun k => by
    have := congrArg (fun z => z k) hy
    simpa using this
  let f : ∀ k, B k → A k := fun k v =>
    if hv : b k v = 0 then (if v = 0 then 0 else Classical.choose (hex k v hv)) else 0
  have hf0 : ∀ k, f k 0 = 0 := fun k => by simp [f]
  have hf : ∀ k, a k (f k (y k)) = y k := fun k => by
    by_cases h0 : y k = 0
    · simp [f, h0]
    · simp only [f, hy' k, dite_true, h0, ite_false]
      exact Classical.choose_spec (hex k (y k) (hy' k))
  refine ⟨DFinsupp.mapRange f hf0 y, ?_⟩
  ext k
  simp [hf]

/-- Cokernel-type four lemma for direct sums. -/
theorem coker_bijective (a : ∀ k, A k →ₗ[ℝ] B k) (b : ∀ k, B k →ₗ[ℝ] D k)
    (a' : A' →ₗ[ℝ] B') (b' : B' →ₗ[ℝ] D')
    (α : (⨁ k, A k) →ₗ[ℝ] A') (β : (⨁ k, B k) →ₗ[ℝ] B') (γ : (⨁ k, D k) →ₗ[ℝ] D')
    (hb : ∀ k, Function.Surjective (b k)) (hcomp : ∀ k x, b k (a k x) = 0)
    (hb' : Function.Surjective b') (hex' : ∀ y, b' y = 0 → ∃ x, a' x = y)
    (hα : Function.Surjective α) (hβ : Function.Bijective β)
    (h₁ : β ∘ₗ DirectSum.lmap a = a' ∘ₗ α) (h₂ : γ ∘ₗ DirectSum.lmap b = b' ∘ₗ β) :
    Function.Bijective γ := by
  have hbs : Function.Surjective (DirectSum.lmap b) := (DirectSum.lmap_surjective b).2 hb
  constructor
  · intro y₁ y₂ hy
    obtain ⟨x₁, rfl⟩ := hbs y₁
    obtain ⟨x₂, rfl⟩ := hbs y₂
    rw [← sub_eq_zero, ← map_sub]
    rw [← sub_eq_zero, ← map_sub, ← map_sub] at hy
    have h3 : b' (β (x₁ - x₂)) = 0 := by
      have := congrArg (fun φ => φ (x₁ - x₂)) h₂
      simp only [LinearMap.comp_apply] at this
      rw [← this]; exact hy
    obtain ⟨z, hz⟩ := hex' _ h3
    obtain ⟨w, rfl⟩ := hα z
    have h4 : β (DirectSum.lmap a w) = β (x₁ - x₂) := by
      have := congrArg (fun φ => φ w) h₁
      simp only [LinearMap.comp_apply] at this
      rw [this, hz]
    have h5 := hβ.1 h4
    rw [← h5]
    ext k
    simp [hcomp]
  · intro d
    obtain ⟨y, rfl⟩ := hb' d
    obtain ⟨x, rfl⟩ := hβ.2 y
    exact ⟨DirectSum.lmap b x, by
      have := congrArg (fun φ => φ x) h₂
      simpa using this⟩

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.DimAlg

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.DimAlg

variable {A B D : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, Module ℝ (A k)]
  [∀ k, AddCommGroup (B k)] [∀ k, Module ℝ (B k)] [∀ k, AddCommGroup (D k)] [∀ k, Module ℝ (D k)]
  {A' B' D' : Type} [AddCommGroup A'] [Module ℝ A'] [AddCommGroup B'] [Module ℝ B']
  [AddCommGroup D'] [Module ℝ D']

/-- Kernel-type four lemma for direct sums. -/
theorem ker_bijective (a : ∀ k, A k →ₗ[ℝ] B k) (b : ∀ k, B k →ₗ[ℝ] D k)
    (a' : A' →ₗ[ℝ] B') (b' : B' →ₗ[ℝ] D')
    (α : (⨁ k, A k) →ₗ[ℝ] A') (β : (⨁ k, B k) →ₗ[ℝ] B') (γ : (⨁ k, D k) →ₗ[ℝ] D')
    (ha : ∀ k, Function.Injective (a k)) (hex : ∀ k (y : B k), b k y = 0 → ∃ x, a k x = y)
    (ha' : Function.Injective a') (hcomp' : ∀ x, b' (a' x) = 0)
    (hβ : Function.Bijective β) (hγ : Function.Injective γ)
    (h₁ : β ∘ₗ DirectSum.lmap a = a' ∘ₗ α) (h₂ : γ ∘ₗ DirectSum.lmap b = b' ∘ₗ β) :
    Function.Bijective α := by
  have hla : Function.Injective (DirectSum.lmap a) := (DirectSum.lmap_injective a).2 ha
  constructor
  · intro x₁ x₂ hx
    apply hla
    apply hβ.1
    have e₁ := congrArg (fun φ => φ x₁) h₁
    have e₂ := congrArg (fun φ => φ x₂) h₁
    simp only [LinearMap.comp_apply] at e₁ e₂
    rw [e₁, e₂, hx]
  · intro y
    obtain ⟨x, hx⟩ := hβ.2 (a' y)
    have h3 : γ (DirectSum.lmap b x) = 0 := by
      have := congrArg (fun φ => φ x) h₂
      simp only [LinearMap.comp_apply] at this
      rw [this, hx, hcomp']
    have h4 : DirectSum.lmap b x = 0 := by
      apply hγ; rw [h3, map_zero]
    obtain ⟨z, rfl⟩ := lmap_exact a b hex x h4
    refine ⟨z, ha' ?_⟩
    have := congrArg (fun φ => φ z) h₁
    simp only [LinearMap.comp_apply] at this
    rw [← this, hx]

/-- Injectivity transported along an injective comparison. -/
theorem inj_of_inj (c : ∀ k, D k →ₗ[ℝ] B k) (c' : D' →ₗ[ℝ] B')
    (γ : (⨁ k, D k) →ₗ[ℝ] D') (β : (⨁ k, B k) →ₗ[ℝ] B')
    (hc : ∀ k, Function.Injective (c k)) (hβ : Function.Injective β)
    (h : β ∘ₗ DirectSum.lmap c = c' ∘ₗ γ) : Function.Injective γ := by
  have hlc : Function.Injective (DirectSum.lmap c) := (DirectSum.lmap_injective c).2 hc
  intro x₁ x₂ hx
  apply hlc
  apply hβ
  have e₁ := congrArg (fun φ => φ x₁) h
  have e₂ := congrArg (fun φ => φ x₂) h
  simp only [LinearMap.comp_apply] at e₁ e₂
  rw [e₁, e₂, hx]

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.DimAlg
