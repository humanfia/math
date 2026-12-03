-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/CompositionNormSign.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.CompatibleNorms
import Submission.Obl.hs304_concrete_character_measures.Descent.IntervalDegreeCalibration
import Submission.Obl.hs304_concrete_character_measures.Descent.NativeCompositionCoherence

/-!
The sign of outgoing composition norms on a connected chart.

For a deck map `g` of a connected chart `W` over `f : W → X` (so `f ∘ g = f`)
which is a square `g = r ∘ r` with a right inverse, the ratio between the
fixed native composition comparison of `(g, f)` and ANY compatible one has
scalar pair `(c, d)` with `0 < c * d` in every degree.

The proof uses only the cocycle of composition norms (CompatibleNorms):
pushing on to a point, the norm of `(g, f)` equals the norm of `(g, W → pt)`;
the cocycle of `(r, r, W → pt)` writes the latter as the square of the norm
of `(r, W → pt)` divided by the norm of `(r, r)`; and the defect of `(r, r)`
lives on the self-equivalence pushed along `g`, where it is transported to
the identity and has ONE scalar for both itself and its actual dual.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent
namespace CompositionNormSign

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_compact_character_class_covariance
open CompatibleNorms
open scoped Classical

noncomputable section

local instance compositionSignDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance compositionSignCore (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance compositionSignSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance compositionSignAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) :=
  ambientLinear X
local instance compositionSignTestLinear (X : TopCat.{0}) : Linear ℝ (TestCategory X) :=
  testLinear X
local instance compositionSignHomologyLinear (X : TopCat.{0}) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).Linear ℝ := by
  letI := Submission.Lib.HS304PointWitt.derived_homology_linear (C := RealSheaf X) q
  change (DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor (RealSheaf X) q).Linear ℝ
  infer_instance
local instance compositionSignLocal {Z : TestSpace} (L : LocalCategoryData Z) :
    L.objects.IsTriangulated := L.triangulated
local instance compositionSignPointSubsingleton : Subsingleton TestSpace.point.top := by
  change Subsingleton ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  infer_instance

/-- Cohomology in one degree of the underlying ambient object. -/
abbrev homologyAt (Y : TestSpace) (q : ℤ) : TestCategory Y.top ⥤ RealSheaf Y.top :=
  testInclusion Y.top ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q

section Probes

variable {j : ℕ} (T : Geometry j)

/-- A point probe has nonzero cohomology in its own degree. -/
theorem pointProbe_homology_not_isZero (W : TestSpace) (q : ℤ) (x : W.top) :
    ¬ IsZero ((homologyAt W q).obj (pointProbe T W q x)) := by
  intro hz
  let e : (homologyAt W q).obj (pointProbe T W q x) ≅
      (skyscraperSheafFunctor x).obj (ModuleCat.of ℝ ℝ) :=
    (DerivedCategory.Plus.homologyFunctor (RealSheaf W.top) q).mapIso
        (pointProbeSourceIso T W q x) ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso (RealSheaf W.top) q).app _
  have hs := hz.of_iso e.symm
  let S := (skyscraperSheafFunctor x).obj (ModuleCat.of ℝ ℝ)
  have hid : (𝟙 S) = (0 : S ⟶ S) := hs.eq_of_src _ _
  let ev := skyscraperEvaluation (K := ℝ) x ⊤ (by trivial)
  have h := congrArg (fun u : S ⟶ S => ev.inv ≫ u.hom.app (op ⊤) ≫ ev.hom) hid
  change ev.inv ≫ 𝟙 _ ≫ ev.hom = ev.inv ≫ 0 ≫ ev.hom at h
  have hR : (𝟙 (ModuleCat.of ℝ ℝ)) = (0 : ModuleCat.of ℝ ℝ ⟶ _) := by
    simpa only [Category.id_comp, Iso.inv_hom_id, comp_zero, zero_comp] using h
  have h1 := congrArg (fun u : ModuleCat.of ℝ ℝ ⟶ ModuleCat.of ℝ ℝ => u.hom 1) hR
  exact one_ne_zero h1

/-- A pushed point probe has nonzero cohomology in its degree. -/
theorem push_homology_not_isZero (X Y : TestSpace) (k : C(X.top, Y.top)) (q : ℤ)
    (x : X.top) :
    ¬ IsZero ((homologyAt Y q).obj ((T.push X Y k).functor.obj (pointProbe T X q x))) := by
  intro hz
  apply pointProbeCohomology_not_isZero T X Y k q x
  exact hz.of_iso ((DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).mapIso
    ((T.underlyingPush X Y k).app (pointProbe T X q x))).symm

/-- The dual of the push of a dual point probe is the pushed probe. -/
def pushDualProbeIso (X Y : TestSpace) (k : C(X.top, Y.top)) (B : TestCategory X.top) :
    (T.duality Y).obj ((T.push X Y k).functor.obj ((T.duality X).obj B)) ≅
      (T.push X Y k).functor.obj B :=
  ((T.duality Y).functor.mapIso ((T.push X Y k).compare B).op).symm ≪≫
    ((T.duality Y).eta ((T.push X Y k).functor.obj B)).symm

theorem push_dual_homology_not_isZero (X Y : TestSpace) (k : C(X.top, Y.top)) (q : ℤ)
    (x : X.top) :
    ¬ IsZero ((homologyAt Y q).obj ((T.duality Y).obj
      ((T.push X Y k).functor.obj ((T.duality X).obj (pointProbe T X q x))))) := by
  intro hz
  exact push_homology_not_isZero T X Y k q x
    (hz.of_iso ((homologyAt Y q).mapIso (pushDualProbeIso T X Y k (pointProbe T X q x))).symm)

/-- The dual of the degree-zero point probe is the point probe of the
pinned point degree. -/
def dualPointProbeIso (W : TestSpace) (x : W.top) :
    (T.duality W).obj (pointProbe T W 0 x) ≅ pointProbe T W (2 * j + 3) x := by
  let P := T.push TestSpace.point W (ContinuousMap.const TestSpace.point.top x)
  let i : T.pointObject⟦(-0 : ℤ)⟧ ≅ T.pointObject :=
    (shiftFunctorZero' (TestCategory TestSpace.point.top) (-0 : ℤ) (by simp)).app T.pointObject
  exact (P.compare (T.pointObject⟦(-0 : ℤ)⟧)).symm ≪≫
    P.functor.mapIso (((T.duality TestSpace.point).functor.mapIso i.op).symm ≪≫ T.pointDual)

theorem dualPointProbe_homology_not_isZero (W : TestSpace) (x : W.top) :
    ¬ IsZero ((homologyAt W (2 * j + 3)).obj ((T.duality W).obj (pointProbe T W 0 x))) := by
  intro hz
  exact pointProbe_homology_not_isZero T W (2 * j + 3) x
    (hz.of_iso ((homologyAt W (2 * j + 3)).mapIso (dualPointProbeIso T W x)).symm)

theorem dual_dual_homology_not_isZero (W : TestSpace) (q : ℤ) (x : W.top) :
    ¬ IsZero ((homologyAt W q).obj ((T.duality W).obj ((T.duality W).obj (pointProbe T W q x)))) := by
  intro hz
  exact pointProbe_homology_not_isZero T W q x
    (hz.of_iso ((homologyAt W q).mapIso ((T.duality W).eta (pointProbe T W q x))))

end Probes

section Chart

variable {j : ℕ} (T : Geometry j) (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
  (hU : IsConnected (U : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))

include hU

/-- Every natural endomorphism of a push from the connected chart has a
scalar pair in each degree, and the same pair after every outgoing push. -/
theorem chart_scalarPair (Y : TestSpace) (k : C(U, Y.top)) (q : ℤ)
    (δ : (T.push (TestSpace.euclideanOpen (2 * j + 3) U) Y k).functor ⟶
      (T.push (TestSpace.euclideanOpen (2 * j + 3) U) Y k).functor) :
    ∃ c d : ℝ, ScalarPair (homologyAt Y q) (T.duality Y) δ c d ∧
      ∀ (Z : TestSpace) (t : C(Y.top, Z.top)),
        ScalarPair (homologyAt Z q) (T.duality Z)
          (Functor.whiskerRight δ (T.push Y Z t).functor) c d := by
  obtain ⟨c, d, hc, hd, hpost⟩ := nativeChart_defect_scalars_independent_of_outgoing T U hU Y k q δ
  exact ⟨c, d, ⟨hc, hd⟩, fun Z t => ⟨fun B => (hpost Z t B).1, fun B => (hpost Z t B).2⟩⟩

omit T in
theorem chart_point : Nonempty U := by
  obtain ⟨z, hz⟩ := hU.nonempty
  exact ⟨⟨z, hz⟩⟩

/-- A given scalar pair survives every outgoing push unchanged. -/
theorem chart_scalarPair_post (Y : TestSpace) (k : C(U, Y.top)) (q : ℤ)
    (δ : (T.push (TestSpace.euclideanOpen (2 * j + 3) U) Y k).functor ⟶
      (T.push (TestSpace.euclideanOpen (2 * j + 3) U) Y k).functor) {c d : ℝ}
    (h : ScalarPair (homologyAt Y q) (T.duality Y) δ c d)
    (Z : TestSpace) (t : C(Y.top, Z.top)) :
    ScalarPair (homologyAt Z q) (T.duality Z)
      (Functor.whiskerRight δ (T.push Y Z t).functor) c d := by
  obtain ⟨c', d', h', hpost⟩ := chart_scalarPair T U hU Y k q δ
  obtain ⟨x⟩ := chart_point U hU
  have e1 : c' = c := scalarPair_unique_left h' h
    ⟨pointProbe T (TestSpace.euclideanOpen (2 * j + 3) U) q x, push_homology_not_isZero T (TestSpace.euclideanOpen (2 * j + 3) U) Y k q x⟩
  have e2 : d' = d := scalarPair_unique_right h' h
    ⟨(T.duality (TestSpace.euclideanOpen (2 * j + 3) U)).obj (pointProbe T (TestSpace.euclideanOpen (2 * j + 3) U) q x),
      push_dual_homology_not_isZero T (TestSpace.euclideanOpen (2 * j + 3) U) Y k q x⟩
  subst e1 e2
  exact hpost Z t

/-- Both scalars of a natural automorphism are nonzero. -/
theorem chart_scalarPair_ne_zero (Y : TestSpace) (k : C(U, Y.top)) (q : ℤ)
    (δ : (T.push (TestSpace.euclideanOpen (2 * j + 3) U) Y k).functor ≅
      (T.push (TestSpace.euclideanOpen (2 * j + 3) U) Y k).functor) {c d : ℝ}
    (h : ScalarPair (homologyAt Y q) (T.duality Y) δ.hom c d) : c ≠ 0 ∧ d ≠ 0 := by
  obtain ⟨x⟩ := chart_point U hU
  let B := pointProbe T (TestSpace.euclideanOpen (2 * j + 3) U) q x
  refine ⟨scalar_ne_zero_of_iso (push_homology_not_isZero T (TestSpace.euclideanOpen (2 * j + 3) U) Y k q x)
    ((homologyAt Y q).mapIso (δ.app B)) (h.1 B), ?_⟩
  exact scalar_ne_zero_of_iso (push_dual_homology_not_isZero T (TestSpace.euclideanOpen (2 * j + 3) U) Y k q x)
    ((homologyAt Y q).mapIso ((T.duality Y).functor.mapIso
      (δ.app ((T.duality (TestSpace.euclideanOpen (2 * j + 3) U)).obj B)).op)) (h.2 ((T.duality (TestSpace.euclideanOpen (2 * j + 3) U)).obj B))

/-- The cocycle of composition norms for a triple out of the chart. -/
theorem chart_composition_norm_cocycle (X Z : TestSpace)
    (g : C(U, U)) (f : C(U, X.top)) (t : C(X.top, Z.top))
    (κ₁ : (T.push (TestSpace.euclideanOpen (2 * j + 3) U)
      (TestSpace.euclideanOpen (2 * j + 3) U) g).CompositionComparison
        (T.push (TestSpace.euclideanOpen (2 * j + 3) U) X f)
        (T.push (TestSpace.euclideanOpen (2 * j + 3) U) X (f.comp g)))
    (κ₂ : (T.push (TestSpace.euclideanOpen (2 * j + 3) U) X (f.comp g)).CompositionComparison
        (T.push X Z t) (T.push (TestSpace.euclideanOpen (2 * j + 3) U) Z (t.comp (f.comp g))))
    (κ₃ : (T.push (TestSpace.euclideanOpen (2 * j + 3) U) X f).CompositionComparison
        (T.push X Z t) (T.push (TestSpace.euclideanOpen (2 * j + 3) U) Z (t.comp f)))
    (κ₄ : (T.push (TestSpace.euclideanOpen (2 * j + 3) U)
      (TestSpace.euclideanOpen (2 * j + 3) U) g).CompositionComparison
        (T.push (TestSpace.euclideanOpen (2 * j + 3) U) Z (t.comp f))
        (T.push (TestSpace.euclideanOpen (2 * j + 3) U) Z ((t.comp f).comp g)))
    (q : ℤ) {c₁ d₁ c₂ d₂ c₃ d₃ c₄ d₄ : ℝ}
    (h₁ : ScalarPair (homologyAt X q) (T.duality X)
      ((nativeCompositionIso T (TestSpace.euclideanOpen (2 * j + 3) U) (TestSpace.euclideanOpen (2 * j + 3) U) X g f).inv ≫ κ₁.iso.hom) c₁ d₁)
    (h₂ : ScalarPair (homologyAt Z q) (T.duality Z)
      ((nativeCompositionIso T (TestSpace.euclideanOpen (2 * j + 3) U) X Z (f.comp g) t).inv ≫ κ₂.iso.hom) c₂ d₂)
    (h₃ : ScalarPair (homologyAt Z q) (T.duality Z)
      ((nativeCompositionIso T (TestSpace.euclideanOpen (2 * j + 3) U) X Z f t).inv ≫ κ₃.iso.hom) c₃ d₃)
    (h₄ : ScalarPair (homologyAt Z q) (T.duality Z)
      ((nativeCompositionIso T (TestSpace.euclideanOpen (2 * j + 3) U) (TestSpace.euclideanOpen (2 * j + 3) U) Z g (t.comp f)).inv ≫ κ₄.iso.hom) c₄ d₄) :
    c₁ * d₁ * (c₂ * d₂) = c₃ * d₃ * (c₄ * d₄) := by
  let W := TestSpace.euclideanOpen (2 * j + 3) U
  obtain ⟨x⟩ := chart_point U hU
  have h₁' := chart_scalarPair_post T U hU X (f.comp g) q _ h₁ Z t
  refine composition_norm_cocycle (H := homologyAt Z q)
    (nativeCompositionIso T W W X g f) (nativeCompositionIso T W X Z (f.comp g) t)
    (nativeCompositionIso T W X Z f t) (nativeCompositionIso T W W Z g (t.comp f))
    (fun B => nativeComposition_hom_assoc T W W X Z g f t B) κ₁ κ₂ κ₃ κ₄ h₁' h₂ h₃ h₄
    ?_ ⟨pointProbe T W q x, push_homology_not_isZero T W Z (t.comp (f.comp g)) q x⟩
    ⟨(T.duality W).obj (pointProbe T W q x),
      push_dual_homology_not_isZero T W Z (t.comp (f.comp g)) q x⟩
  intro τ
  obtain ⟨c, d, hτ, -⟩ := chart_scalarPair T U hU Z (t.comp (f.comp g)) q τ
  exact ⟨c, d, hτ⟩

/-- Norms of composition defects only depend on the two maps, not on the
compatible comparison chosen for them. -/
theorem chart_composition_norm_congr (Y Z : TestSpace)
    (a a' : C(U, Y.top)) (b b' : C(Y.top, Z.top)) (ha : a = a') (hb : b = b')
    (κ : (T.push (TestSpace.euclideanOpen (2 * j + 3) U) Y a).CompositionComparison
      (T.push Y Z b) (T.push (TestSpace.euclideanOpen (2 * j + 3) U) Z (b.comp a)))
    (κ' : (T.push (TestSpace.euclideanOpen (2 * j + 3) U) Y a').CompositionComparison
      (T.push Y Z b') (T.push (TestSpace.euclideanOpen (2 * j + 3) U) Z (b'.comp a')))
    (q : ℤ) {c d c' d' : ℝ}
    (h : ScalarPair (homologyAt Z q) (T.duality Z)
      ((nativeCompositionIso T (TestSpace.euclideanOpen (2 * j + 3) U) Y Z a b).inv ≫ κ.iso.hom) c d)
    (h' : ScalarPair (homologyAt Z q) (T.duality Z)
      ((nativeCompositionIso T (TestSpace.euclideanOpen (2 * j + 3) U) Y Z a' b').inv ≫ κ'.iso.hom) c' d') :
    c * d = c' * d' := by
  subst ha hb
  let W := TestSpace.euclideanOpen (2 * j + 3) U
  obtain ⟨x⟩ := chart_point U hU
  refine defect_norm_independent (nativeCompositionIso T W Y Z a b)
    (compositionCompatible κ) (compositionCompatible κ') h h' ?_
    ⟨pointProbe T W q x, push_homology_not_isZero T W Z (b.comp a) q x⟩
    ⟨(T.duality W).obj (pointProbe T W q x), push_dual_homology_not_isZero T W Z (b.comp a) q x⟩
  intro τ
  obtain ⟨c, d, hτ, -⟩ := chart_scalarPair T U hU Z (b.comp a) q τ
  exact ⟨c, d, hτ⟩

end Chart

section Identity

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]

/-- The bidual transpose of a natural endomorphism of the identity. -/
def identityDualEnd (D : Duality C) (θ : 𝟭 C ⟶ 𝟭 C) : 𝟭 C ⟶ 𝟭 C where
  app A := (D.eta A).hom ≫ D.map (θ.app (D.obj A)) ≫ (D.eta A).inv
  naturality A A' f := by
    have he : f ≫ (D.eta A').hom = (D.eta A).hom ≫ D.map (D.map f) :=
      D.bidual.hom.naturality f
    have hθ : D.map (θ.app (D.obj A)) ≫ D.map (D.map f) =
        D.map (D.map f) ≫ D.map (θ.app (D.obj A')) := by
      rw [← Duality.map_comp, ← Duality.map_comp]
      congr 1
      exact θ.naturality (D.map f)
    have he' : D.map (D.map f) ≫ (D.eta A').inv = (D.eta A).inv ≫ f := by
      rw [Iso.comp_inv_eq, Category.assoc, he, Iso.inv_hom_id_assoc]
    simp only [Functor.id_map, Category.assoc]
    rw [reassoc_of% he, ← reassoc_of% hθ, he']

theorem identityDualEnd_app_dual (D : Duality C) (θ : 𝟭 C ⟶ 𝟭 C) (A : C) :
    (identityDualEnd D θ).app (D.obj A) = D.map (θ.app A) := by
  have hc : (D.eta (D.obj A)).hom ≫ D.map (D.eta A).hom = 𝟙 _ := D.coherence A
  have hinv : (D.eta (D.obj A)).inv = D.map (D.eta A).hom :=
    ((Iso.hom_comp_eq_id _).mp hc).symm
  have hn : (D.eta A).hom ≫ θ.app (D.obj (D.obj A)) = θ.app A ≫ (D.eta A).hom :=
    θ.naturality (D.eta A).hom
  have hθ : θ.app (D.obj (D.obj A)) = (D.eta A).inv ≫ θ.app A ≫ (D.eta A).hom := by
    rw [← hn, Iso.inv_hom_id_assoc]
  change (D.eta (D.obj A)).hom ≫ D.map (θ.app (D.obj (D.obj A))) ≫ (D.eta (D.obj A)).inv =
    D.map (θ.app A)
  rw [hθ, Duality.map_comp, Duality.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hc, hinv, dual_map_inv_hom, Category.comp_id]

end Identity

section IdentityChart

variable {j : ℕ} (T : Geometry j) (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
  (hU : IsConnected (U : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))

include hU

/-- A natural endomorphism of the identity of the connected chart has ONE
scalar, the same in every degree for itself and for its actual dual. -/
theorem identityChart_scalarPair
    (θ : 𝟭 (TestCategory (TestSpace.euclideanOpen (2 * j + 3) U).top) ⟶ 𝟭 _) :
    ∃ l : ℝ, ∀ q : ℤ, ScalarPair (homologyAt (TestSpace.euclideanOpen (2 * j + 3) U) q)
      (T.duality (TestSpace.euclideanOpen (2 * j + 3) U)) θ l l := by
  let W := TestSpace.euclideanOpen (2 * j + 3) U
  obtain ⟨c, hc, -⟩ := identityChart_naturalEnd_homology_scalar_all_degrees T U hU θ
  obtain ⟨c', hc', -⟩ := identityChart_naturalEnd_homology_scalar_all_degrees T U hU
    (identityDualEnd (T.duality W) θ)
  have hdual : ∀ (q : ℤ) (A : TestCategory W.top),
      (homologyAt W q).map ((T.duality W).map (θ.app A)) = c' • 𝟙 _ := by
    intro q A
    rw [← identityDualEnd_app_dual]
    exact hc' q ((T.duality W).obj A)
  obtain ⟨x⟩ := chart_point U hU
  let B := pointProbe T W 0 x
  have hexact : (testInclusion W.top).map (θ.app B) = c • 𝟙 _ :=
    ambientEnd_eq_scalar_of_single B.obj 0 _ (pointProbeSourceIso T W 0 x) _ c (hc 0 B)
  have hθ : θ.app B = c • 𝟙 B := (testInclusion W.top).map_injective (by rw [hexact]; rfl)
  have hD : (T.duality W).map (θ.app B) = c • 𝟙 _ := by
    rw [hθ, T.linear]
    erw [Duality.map_id]
  have h1 := hdual (2 * j + 3) B
  rw [hD, CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id] at h1
  have hcc : c = c' := scalar_unique_of_ne_zero (dualPointProbe_homology_not_isZero T W x) h1
  subst hcc
  exact ⟨c, fun q => ⟨hc q, hdual q⟩⟩

/-- The norm of a natural automorphism of the identity is a positive square. -/
theorem identityChart_norm_pos
    (θ : 𝟭 (TestCategory (TestSpace.euclideanOpen (2 * j + 3) U).top) ≅ 𝟭 _) (q : ℤ)
    {c d : ℝ} (h : ScalarPair (homologyAt (TestSpace.euclideanOpen (2 * j + 3) U) q)
      (T.duality (TestSpace.euclideanOpen (2 * j + 3) U)) θ.hom c d) : 0 < c * d := by
  let W := TestSpace.euclideanOpen (2 * j + 3) U
  obtain ⟨l, hl⟩ := identityChart_scalarPair T U hU θ.hom
  obtain ⟨x⟩ := chart_point U hU
  have e1 : l = c := scalarPair_unique_left (hl q) h
    ⟨pointProbe T W q x, pointProbe_homology_not_isZero T W q x⟩
  have e2 : l = d := scalarPair_unique_right (hl q) h
    ⟨(T.duality W).obj (pointProbe T W q x), dual_dual_homology_not_isZero T W q x⟩
  subst e1 e2
  have hne : l ≠ 0 := scalar_ne_zero_of_iso (pointProbe_homology_not_isZero T W q x)
    ((homologyAt W q).mapIso (θ.app (pointProbe T W q x))) (h.1 _)
  exact mul_self_pos.mpr hne

/-- On the self-equivalence pushed along a map with a right inverse, every
natural endomorphism has equal scalar and dual scalar in each degree. -/
theorem selfEquivalence_scalarPair_eq (h hi : C(U, U))
    (hhi : h.comp hi = ContinuousMap.id U)
    (δ : (T.push (TestSpace.euclideanOpen (2 * j + 3) U)
        (TestSpace.euclideanOpen (2 * j + 3) U) h).functor ⟶
      (T.push (TestSpace.euclideanOpen (2 * j + 3) U)
        (TestSpace.euclideanOpen (2 * j + 3) U) h).functor)
    (q : ℤ) {c d : ℝ} (hδ : ScalarPair (homologyAt (TestSpace.euclideanOpen (2 * j + 3) U) q)
      (T.duality (TestSpace.euclideanOpen (2 * j + 3) U)) δ c d) : c = d := by
  let W := TestSpace.euclideanOpen (2 * j + 3) U
  have key : ∀ m : C(U, U), m = ContinuousMap.id U →
      Nonempty ((T.push W W m).functor ≅ 𝟭 (TestCategory W.top)) := by
    rintro m rfl
    exact ⟨(T.identityComparison W).some.iso⟩
  obtain ⟨β⟩ := key (h.comp hi) hhi
  let α : (T.push W W hi).functor ⋙ (T.push W W h).functor ≅ 𝟭 (TestCategory W.top) :=
    nativeCompositionIso T W W W hi h ≪≫ β
  have hθ := scalarPair_conj α (scalarPair_whiskerLeft (T.push W W hi).functor hδ)
  obtain ⟨l, hl⟩ := identityChart_scalarPair T U hU
    (α.inv ≫ Functor.whiskerLeft (T.push W W hi).functor δ ≫ α.hom)
  obtain ⟨x⟩ := chart_point U hU
  have e1 : l = c := scalarPair_unique_left (hl q) hθ
    ⟨pointProbe T W q x, pointProbe_homology_not_isZero T W q x⟩
  have e2 : l = d := scalarPair_unique_right (hl q) hθ
    ⟨(T.duality W).obj (pointProbe T W q x), dual_dual_homology_not_isZero T W q x⟩
  rw [← e1, ← e2]

end IdentityChart

section Sign

variable {j : ℕ} (T : Geometry j) (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
  (hU : IsConnected (U : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))

include hU

/-- The composition defect of a self-composite with a right-inverse map has
a positive norm. -/
theorem square_composition_norm_pos (r gi : C(U, U))
    (hgi : (r.comp r).comp gi = ContinuousMap.id U)
    (κ : (T.push (TestSpace.euclideanOpen (2 * j + 3) U)
      (TestSpace.euclideanOpen (2 * j + 3) U) r).CompositionComparison
        (T.push (TestSpace.euclideanOpen (2 * j + 3) U)
          (TestSpace.euclideanOpen (2 * j + 3) U) r)
        (T.push (TestSpace.euclideanOpen (2 * j + 3) U)
          (TestSpace.euclideanOpen (2 * j + 3) U) (r.comp r)))
    (q : ℤ) {c d : ℝ}
    (h : ScalarPair (homologyAt (TestSpace.euclideanOpen (2 * j + 3) U) q)
      (T.duality (TestSpace.euclideanOpen (2 * j + 3) U))
      ((nativeCompositionIso T (TestSpace.euclideanOpen (2 * j + 3) U) (TestSpace.euclideanOpen (2 * j + 3) U)
        (TestSpace.euclideanOpen (2 * j + 3) U) r r).inv ≫ κ.iso.hom) c d) :
    0 < c * d := by
  have hcd := selfEquivalence_scalarPair_eq T U hU (r.comp r) gi hgi _ q h
  subst hcd
  have hne := (chart_scalarPair_ne_zero T U hU (TestSpace.euclideanOpen (2 * j + 3) U) (r.comp r) q
    ((nativeCompositionIso T (TestSpace.euclideanOpen (2 * j + 3) U) (TestSpace.euclideanOpen (2 * j + 3) U)
      (TestSpace.euclideanOpen (2 * j + 3) U) r r).symm ≪≫ κ.iso) h).1
  exact mul_self_pos.mpr hne

/-- THE SIGN. For a deck map `g = r ∘ r` of the connected chart over
`f` (`f ∘ g = f`) with a right inverse, the ratio of the fixed native
composition comparison of `(g, f)` to ANY compatible one has a positive
norm in every degree. -/
theorem deck_composition_norm_pos (X : TestSpace) (g gi r : C(U, U))
    (hgi : g.comp gi = ContinuousMap.id U) (hr : r.comp r = g)
    (f : C(U, X.top)) (hf : f.comp g = f)
    (κ : (T.push (TestSpace.euclideanOpen (2 * j + 3) U)
      (TestSpace.euclideanOpen (2 * j + 3) U) g).CompositionComparison
        (T.push (TestSpace.euclideanOpen (2 * j + 3) U) X f)
        (T.push (TestSpace.euclideanOpen (2 * j + 3) U) X (f.comp g)))
    (q : ℤ) {c d : ℝ}
    (h : ScalarPair (homologyAt X q) (T.duality X)
      ((nativeCompositionIso T (TestSpace.euclideanOpen (2 * j + 3) U) (TestSpace.euclideanOpen (2 * j + 3) U) X g f).inv ≫ κ.iso.hom) c d) : 0 < c * d := by
  let W := TestSpace.euclideanOpen (2 * j + 3) U
  let P := TestSpace.point
  let tX : C(X.top, P.top) := ContinuousMap.const _ ⟨0, rfl⟩
  let tW : C(U, P.top) := tX.comp f
  -- the scalar pair of the defect of an arbitrary pair out of the chart
  have pair : ∀ (Y Z : TestSpace) (a : C(U, Y.top)) (b : C(Y.top, Z.top)),
      ∃ (κ : (T.push W Y a).CompositionComparison (T.push Y Z b) (T.push W Z (b.comp a)))
        (c d : ℝ), ScalarPair (homologyAt Z q) (T.duality Z)
          ((nativeCompositionIso T W Y Z a b).inv ≫ κ.iso.hom) c d ∧ c ≠ 0 ∧ d ≠ 0 := by
    intro Y Z a b
    let κ := (T.compositionComparison W Y Z a b).some
    obtain ⟨c, d, hcd, -⟩ := chart_scalarPair T U hU Z (b.comp a) q
      ((nativeCompositionIso T W Y Z a b).inv ≫ κ.iso.hom)
    exact ⟨κ, c, d, hcd, chart_scalarPair_ne_zero T U hU Z (b.comp a) q
      ((nativeCompositionIso T W Y Z a b).symm ≪≫ κ.iso) hcd⟩
  -- first cocycle: (g, f, X → pt)
  obtain ⟨κ₂, c₂, d₂, h₂, -, -⟩ := pair X P (f.comp g) tX
  obtain ⟨κ₃, c₃, d₃, h₃, hc₃, hd₃⟩ := pair X P f tX
  obtain ⟨κ₄, c₄, d₄, h₄, -, -⟩ := pair W P g tW
  have cocycle₁ := chart_composition_norm_cocycle T U hU X P g f tX κ κ₂ κ₃ κ₄ q h h₂ h₃ h₄
  have e₂ : c₂ * d₂ = c₃ * d₃ :=
    chart_composition_norm_congr T U hU X P (f.comp g) f tX tX hf rfl κ₂ κ₃ q h₂ h₃
  have hn₁ : c * d = c₄ * d₄ := by
    have h3 : c₃ * d₃ ≠ 0 := mul_ne_zero hc₃ hd₃
    rw [e₂] at cocycle₁
    have := cocycle₁.trans (mul_comm _ _)
    exact mul_right_cancel₀ h3 this
  -- second cocycle: (r, r, W → pt)
  obtain ⟨κ₁', c₁', d₁', h₁', -, -⟩ := pair W W r r
  obtain ⟨κ₂', c₂', d₂', h₂', -, -⟩ := pair W P (r.comp r) tW
  obtain ⟨κ₃', c₃', d₃', h₃', hc₃', hd₃'⟩ := pair W P r tW
  obtain ⟨κ₄', c₄', d₄', h₄', -, -⟩ := pair W P r (tW.comp r)
  have cocycle₂ := chart_composition_norm_cocycle T U hU W P r r tW κ₁' κ₂' κ₃' κ₄' q
    h₁' h₂' h₃' h₄'
  have e₂' : c₂' * d₂' = c₄ * d₄ :=
    chart_composition_norm_congr T U hU W P (r.comp r) g tW tW hr rfl κ₂' κ₄ q h₂' h₄
  have htr : tW.comp r = tW := ContinuousMap.ext fun _ => Subsingleton.elim _ _
  have e₄' : c₄' * d₄' = c₃' * d₃' :=
    chart_composition_norm_congr T U hU W P r r (tW.comp r) tW rfl htr κ₄' κ₃' q h₄' h₃'
  have hpos₁ : 0 < c₁' * d₁' := square_composition_norm_pos T U hU r gi (by rw [hr]; exact hgi)
    κ₁' q h₁'
  have hpos₃ : 0 < (c₃' * d₃') * (c₃' * d₃') := by
    exact mul_self_pos.mpr (mul_ne_zero hc₃' hd₃')
  rw [e₂', e₄'] at cocycle₂
  rw [hn₁]
  by_contra hneg
  have hle : c₄ * d₄ ≤ 0 := not_lt.mp hneg
  have : c₁' * d₁' * (c₄ * d₄) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos₁.le hle
  linarith

/-- The same sign for a compatible comparison into the push along `f`
itself, after any compatible identification `E` of the pushes along
`f ∘ g` and `f` (for instance the transport along `f ∘ g = f`). -/
theorem deck_composition_norm_pos_of_compatible (X : TestSpace) (g gi r : C(U, U))
    (hgi : g.comp gi = ContinuousMap.id U) (hr : r.comp r = g)
    (f : C(U, X.top)) (hf : f.comp g = f)
    (σ : DualityFunctor.CompatibleIso
      ((T.push (TestSpace.euclideanOpen (2 * j + 3) U) (TestSpace.euclideanOpen (2 * j + 3) U) g).comp (T.push (TestSpace.euclideanOpen (2 * j + 3) U) X f)) (T.push (TestSpace.euclideanOpen (2 * j + 3) U) X f))
    (E : DualityFunctor.CompatibleIso (T.push (TestSpace.euclideanOpen (2 * j + 3) U) X (f.comp g)) (T.push (TestSpace.euclideanOpen (2 * j + 3) U) X f))
    (q : ℤ) {c d : ℝ}
    (h : ScalarPair (homologyAt X q) (T.duality X)
      ((nativeCompositionIso T (TestSpace.euclideanOpen (2 * j + 3) U) (TestSpace.euclideanOpen (2 * j + 3) U) X g f ≪≫ E.iso).inv ≫ σ.iso.hom) c d) :
    0 < c * d := by
  let σ' := compatibleTrans σ (compatibleSymm E)
  let κ : (T.push (TestSpace.euclideanOpen (2 * j + 3) U) (TestSpace.euclideanOpen (2 * j + 3) U) g).CompositionComparison (T.push (TestSpace.euclideanOpen (2 * j + 3) U) X f)
      (T.push (TestSpace.euclideanOpen (2 * j + 3) U) X (f.comp g)) :=
    { iso := σ'.iso, coherent := σ'.coherent }
  have hconj := scalarPair_conj E.iso.symm h
  have heq : E.iso.symm.inv ≫ ((nativeCompositionIso T (TestSpace.euclideanOpen (2 * j + 3) U) (TestSpace.euclideanOpen (2 * j + 3) U) X g f ≪≫ E.iso).inv ≫
      σ.iso.hom) ≫ E.iso.symm.hom =
      (nativeCompositionIso T (TestSpace.euclideanOpen (2 * j + 3) U) (TestSpace.euclideanOpen (2 * j + 3) U) X g f).inv ≫ κ.iso.hom := by
    refine NatTrans.ext (funext fun B => ?_)
    change (E.iso.app B).hom ≫ (((E.iso.app B).inv ≫
      ((nativeCompositionIso T (TestSpace.euclideanOpen (2 * j + 3) U) (TestSpace.euclideanOpen (2 * j + 3) U) X g f).app B).inv) ≫ (σ.iso.app B).hom) ≫
        (E.iso.app B).inv =
      ((nativeCompositionIso T (TestSpace.euclideanOpen (2 * j + 3) U) (TestSpace.euclideanOpen (2 * j + 3) U) X g f).app B).inv ≫
        ((σ.iso.app B).hom ≫ (E.iso.app B).inv)
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [heq] at hconj
  exact deck_composition_norm_pos T U hU X g gi r hgi hr f hf κ q hconj

end Sign

section Puncture

variable {j : ℕ} (T : Geometry j)

/-- A global scalar pair is also the scalar pair after the fixed native
puncturing, for the actual local dual. -/
theorem punctured_scalarPair_of_global (X : TestSpace) (b : X.top)
    {C : Type*} [Category* C] {F : C ⥤ TestCategory X.top} (δ : F ⟶ F) (q : ℤ) {c d : ℝ}
    (h : ScalarPair (homologyAt X q) (T.duality X) δ c d) :
    ScalarPair (localInclusion (T.localData (puncture X b)) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X b).top) q)
      (T.localTheory.duality (puncture X b))
      (Functor.whiskerRight δ (restrictedCoreFunctor T X b).functor) c d := by
  let G := restrictedCoreFunctor T X b
  let K := localInclusion (T.localData (puncture X b)) ⋙
    DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X b).top) q
  refine ⟨fun B => restrictedCoreEnd_homology_scalar_of_global T X b (F.obj B) (δ.app B) q c
    (h.1 B), fun B => ?_⟩
  have hd := restrictedCoreEnd_homology_scalar_of_global T X b _
    ((T.duality X).map (δ.app B)) q d (h.2 B)
  have hn := G.naturality (δ.app B)
  let e := G.compare (F.obj B)
  have hconj : (T.localTheory.duality (puncture X b)).map (G.functor.map (δ.app B)) =
      e.inv ≫ G.functor.map ((T.duality X).map (δ.app B)) ≫ e.hom := by
    rw [hn, Iso.inv_hom_id_assoc]
  change K.map ((T.localTheory.duality (puncture X b)).map (G.functor.map (δ.app B))) = d • 𝟙 _
  rw [hconj, K.map_comp, K.map_comp]
  erw [hd]
  rw [Linear.smul_comp]
  erw [Category.id_comp]
  rw [Linear.comp_smul, ← K.map_comp, Iso.inv_hom_id, K.map_id]
  rfl

end Puncture

end
end CompositionNormSign
end Submission.hs304_concrete_character_measures.Descent
