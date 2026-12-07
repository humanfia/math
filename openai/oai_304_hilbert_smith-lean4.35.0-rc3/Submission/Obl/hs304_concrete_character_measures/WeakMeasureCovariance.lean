import Submission.Obl.hs304_concrete_character_measures.CorrectedAbsorption
import Submission.Obl.hs304_concrete_character_measures.NativeEvaluatedRefinement
import Submission.Obl.hs304_concrete_character_measures.WeakPushedGerm
import Submission.Obl.hs304_concrete_character_measures.WeakNeighborhoodComparison
import Submission.Obl.hs304_compact_character_class_covariance.PushedProjectors
import Submission.Obl.hs304_compact_character_class_covariance.CovarianceAssembly
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.Localization.Linear

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open Submission.Obl.hs304_compact_character_class_covariance
open Submission.Obl.hs304_compact_character_class_covariance.Intermediates
open Submission.Obl.hs304_compact_source_germ_calculus
open Evaluated

noncomputable section

local instance weakMeasureDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance weakMeasureRational (X : TopCat.{0}) : Linear ℚ (RealSheaf X) :=
  realSheafRationalLinear X
local instance weakMeasureTests (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance weakMeasureLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance weakMeasureElementary {B : Type*} [Category* B] [Preadditive B]
    [HasShift B ℤ] [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive]
    [Pretriangulated B] (D : Submission.Lib.HS304SheafWitt.Duality B) :
    (parentDuality D).functor.Additive := D.additive

/-- Per-subset binary corrections retain the exact same-image identities. -/
theorem nativeCorrectedBinaryProjectors_absorption
    {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top))
    [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit] [IsIso (C.kappa T X t)]
    (hsa : EvaluatedNativeAdjoints T C X t)
    (E : Set (CommGroup.primaryComponent Circle p)) :
    nativeProjector T C X t E ≫ (nativeCorrectedBinaryProjectors T C X t hsa E).projector {false} =
        nativeProjector T C X t E ∧
      (nativeCorrectedBinaryProjectors T C X t hsa E).projector {false} ≫
        nativeProjector T C X t E =
          (nativeCorrectedBinaryProjectors T C X t hsa E).projector {false} := by
  let D := T.localTheory.duality (puncture X (t C.infinity))
  let A := parentForm D (spectralForm T C X t)
  let P := nativeEvaluatedProjectors T C X t hsa
  let φ := nativeAdjointEvaluation T (puncture X (t C.infinity)) (spectralForm T C X t)
  let hn := nativeAdjointEvaluation_nil_kernel T (puncture X (t C.infinity)) (spectralForm T C X t)
  exact binaryCorrectedProjectors_absorption A φ hn (P.projector E)
    (P.idempotent E) (P.evaluatedAdjoint E)

section Quotient

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X Y : TestSpace) (t : C(C.Orbit, X.top)) (g : C(X.top, Y.top))
    (U : Opens X.top) (V : Opens Y.top) (Q : LocalizedTheory T X U) (R : LocalizedTheory T Y V)
    [hsQ : (supportIn T X U).IsTriangulated] [hsR : (supportIn T Y V).IsTriangulated]
    (K : Intermediates.QuotientPush T X Y g U V Q R)
    (v : DualityFunctor.CompositionComparison
      (T.push (TestSpace.sphere (2 * j + 3)) X (C.testMap X t))
      (T.push X Y g) (T.push (TestSpace.sphere (2 * j + 3)) Y (C.testMap Y (g.comp t))))

/-- Actual quotient push and native composition transport on endomorphisms. -/
def chartQuotientEndMap : End (Q.projection.functor.obj (totalForm T C X t).obj) →*
    End (R.projection.functor.obj (totalForm T C Y (g.comp t)).obj) :=
  (((K.comparison.iso.app (totalForm T C X t).obj) ≪≫
    R.projection.functor.mapIso (v.iso.app (spherePlane T).obj)).conj.toMonoidHom).comp
      (Functor.mapEnd (Q.projection.functor.obj (totalForm T C X t).obj) K.exactFunctor.functor)

theorem chartQuotientEndMap_apply (a : End (Q.projection.functor.obj (totalForm T C X t).obj)) :
    chartQuotientEndMap T C X Y t g U V Q R K v a =
      R.projection.functor.map (v.iso.app (spherePlane T).obj).inv ≫
        quotientPushMap T X Y g U V Q R K a ≫
          R.projection.functor.map (v.iso.app (spherePlane T).obj).hom := by
  change ((K.comparison.iso.app (totalForm T C X t).obj) ≪≫
    R.projection.functor.mapIso (v.iso.app (spherePlane T).obj)).inv ≫
      K.exactFunctor.functor.map a ≫
        ((K.comparison.iso.app (totalForm T C X t).obj) ≪≫
          R.projection.functor.mapIso (v.iso.app (spherePlane T).obj)).hom = _
  simp only [Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv, Functor.mapIso_hom,
    quotientPushMap, Category.assoc]
  rfl

include v in
/-- Corrected source and target binary families have the same actual
quotient class after push, from the original canonical-model ghost alone. -/
theorem weakQuotientProjectorCovariance
    [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit]
    [IsIso (C.kappa T X t)] [IsIso (C.kappa T Y (g.comp t))]
    (hg : IsClosedMap g) (hb : t C.infinity ∈ U) (hUV : Set.MapsTo g U V)
    (G : Q.Germs) (G' : R.Germs)
    (hsa : EvaluatedNativeAdjoints T C X t)
    (hsa' : EvaluatedNativeAdjoints T C Y (g.comp t))
    (E : Set (CommGroup.primaryComponent Circle p)) :
    K.classMap (germProjectorClass Q G (t C.infinity) hb (totalForm T C X t)
      (nativeCorrectedBinaryProjectors T C X t hsa E) {false}) =
      germProjectorClass R G' ((g.comp t) C.infinity) (hUV hb) (totalForm T C Y (g.comp t))
        (nativeCorrectedBinaryProjectors T C Y (g.comp t) hsa' E) {false} := by
  let A := totalForm T C X t
  let B := totalForm T C Y (g.comp t)
  let Px := nativeCorrectedBinaryProjectors T C X t hsa E
  let Py := nativeCorrectedBinaryProjectors T C Y (g.comp t) hsa' E
  let P := G.mapProjectors Q (t C.infinity) hb A Px
  let P' := G'.mapProjectors R ((g.comp t) C.infinity) (hUV hb) B Py
  let Ppush := compositeQuotientProjectors T (TestSpace.sphere (2 * j + 3)) X Y
    (C.testMap X t) g U V Q R K v (spherePlane T) P
  let M := chartQuotientEndMap T C X Y t g U V Q R K v
  let e₀ : End (Q.projection.functor.obj A.obj) :=
    G.hom (t C.infinity) hb A.obj A.obj (nativeProjector T C X t E)
  let f₀ : End (R.projection.functor.obj B.obj) :=
    G'.hom ((g.comp t) C.infinity) (hUV hb) B.obj B.obj (nativeProjector T C Y (g.comp t) E)
  let q₀ : End (Q.projection.functor.obj A.obj) := P.projector {false}
  let r₀ : End (R.projection.functor.obj B.obj) := P'.projector {false}
  have hx := nativeCorrectedBinaryProjectors_absorption T C X t hsa E
  have hy := nativeCorrectedBinaryProjectors_absorption T C Y (g.comp t) hsa' E
  have hxe : q₀ * e₀ = e₀ :=
    (G.composition (t C.infinity) hb A.obj A.obj A.obj _ _).symm.trans
      (congrArg (G.hom (t C.infinity) hb A.obj A.obj) hx.1)
  have hex : e₀ * q₀ = q₀ :=
    (G.composition (t C.infinity) hb A.obj A.obj A.obj _ _).symm.trans
      (congrArg (G.hom (t C.infinity) hb A.obj A.obj) hx.2)
  have hyr : r₀ * f₀ = f₀ :=
    (G'.composition ((g.comp t) C.infinity) (hUV hb) B.obj B.obj B.obj _ _).symm.trans
      (congrArg (G'.hom ((g.comp t) C.infinity) (hUV hb) B.obj B.obj) hy.1)
  have hfr : f₀ * r₀ = r₀ :=
    (G'.composition ((g.comp t) C.infinity) (hUV hb) B.obj B.obj B.obj _ _).symm.trans
      (congrArg (G'.hom ((g.comp t) C.infinity) (hUV hb) B.obj B.obj) hy.2)
  have hpush : Ppush.projector {false} = M q₀ := by
    rw [compositeQuotientProjectors_projector, chartQuotientEndMap_apply]
  have he : M e₀ = weakPushedProjector T C X Y t g v U V hb Q R G K E :=
    chartQuotientEndMap_apply T C X Y t g U V Q R K v e₀
  have hef : HasGhostNeighborhood T Y V R B.obj (M e₀ - f₀) := by
    rw [he]
    exact weakPushedProjector_difference_hasGhostNeighborhood T C X Y t g v hg U V hb hUV Q R G G' K E
  have hm := compositeQuotientProjectors_class T (TestSpace.sphere (2 * j + 3)) X Y
    (C.testMap X t) g U V Q R K v (spherePlane T) P {false}
  change K.classMap (nativeProjectorClass Q.duality (Q.projection.toDualityFunctor.mapForm A) P {false}) =
    nativeProjectorClass R.duality (R.projection.toDualityFunctor.mapForm B) Ppush {false} at hm
  change K.classMap (nativeProjectorClass Q.duality (Q.projection.toDualityFunctor.mapForm A) P {false}) =
    nativeProjectorClass R.duality (R.projection.toDualityFunctor.mapForm B) P' {false}
  rw [hm]
  apply nativeProjectorClass_eq_of_corrected_ghost_difference T (germLocalization j T)
    Y V R B Ppush P' {false} (M e₀) f₀
  · rw [hpush]
    exact (map_mul M q₀ e₀).symm.trans (congrArg M hxe)
  · rw [hpush]
    exact (map_mul M e₀ q₀).symm.trans (congrArg M hex)
  · exact hyr
  · exact hfr
  · exact hef

end Quotient

local instance weakMeasureCompact (X : CompactTest) : CompactSpace X.space.top := X.compact
local instance weakMeasureT2 (X : TestSpace) : T2Space X.top := testT2 X

/-- Compact covariance for the corrected integral measure requires only
evaluated adjoints at the two ends. The fixed integral Witt carrier is retained. -/
theorem nativeEvaluatedIntegralMeasure_covariance
    {j p : ℕ} [Fact p.Prime] (T : Geometry j) (L : LocalizationSystem T)
    (C : Chart j p) (X Y : CompactTest) (t : C(C.Orbit, X.space.top))
    (g : C(X.space.top, Y.space.top))
    [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit]
    [IsIso (C.kappa T X.space t)] [IsIso (C.kappa T Y.space (g.comp t))]
    (hsa : EvaluatedNativeAdjoints T C X.space t)
    (hsa' : EvaluatedNativeAdjoints T C Y.space (g.comp t))
    (E : Set (CommGroup.primaryComponent Circle p)) :
    T.wittPush X.space Y.space g (nativeEvaluatedIntegralMeasure T L C X t hsa E) =
      nativeEvaluatedIntegralMeasure T L C Y (g.comp t) hsa' E := by
  let b := t C.infinity
  let b' := (g.comp t) C.infinity
  let V := neighborhood Y b'
  obtain ⟨U, hb, _, hUV, hne, hc⟩ := CovarianceAssembly.compatibleNeighborhood X Y g b
    (neighborhood X b) (mem_neighborhood X b) V (mem_neighborhood Y b')
  let Q := L.localize X U hne hc
  let R := L.atPoint Y b'
  letI := Q.supportTriangulated
  letI := R.supportTriangulated
  let G : Q.Germs := L.germs X U hne hc
  let G' : R.Germs := L.pointGerms Y b'
  let A := totalForm T C X.space t
  let B := totalForm T C Y.space (g.comp t)
  let Px := nativeCorrectedBinaryProjectors T C X.space t hsa E
  let Py := nativeCorrectedBinaryProjectors T C Y.space (g.comp t) hsa' E
  let a := germProjectorClass Q G b hb A Px {false}
  let a' := germProjectorClass R G' b' (hUV hb) B Py {false}
  have hsource : nativeEvaluatedIntegralMeasure T L C X t hsa E = Q.equivalence.symm a :=
    nativeEvaluatedIntegralMeasure_eq_neighborhoodProjectorClass T C L X t hsa E U hb hc
  have htarget : nativeEvaluatedIntegralMeasure T L C Y (g.comp t) hsa' E = R.equivalence.symm a' :=
    nativeEvaluatedIntegralMeasure_eq_binary T C L Y (g.comp t) hsa' E
  let K := Submission.Obl.hs304_compact_character_class_covariance.quotientPush
    T X.space Y.space g U V hUV Q R
  let v := Classical.choice (T.compositionComparison (TestSpace.sphere (2 * j + 3))
    X.space Y.space (C.testMap X.space t) g)
  have hclass : K.classMap a = a' :=
    weakQuotientProjectorCovariance T C X.space Y.space t g U V Q R K v
      g.continuous.isClosedMap hb hUV G G' hsa hsa' E
  rw [hsource, htarget]
  apply R.bijective.1
  calc
    R.wittMap (T.wittPush X.space Y.space g (Q.equivalence.symm a)) =
        K.classMap (Q.wittMap (Q.equivalence.symm a)) := (K.square _).symm
    _ = K.classMap a := congrArg K.classMap (Q.equivalence.apply_symm_apply a)
    _ = a' := hclass
    _ = R.wittMap (R.equivalence.symm a') := (R.equivalence.apply_symm_apply a').symm

end
end Submission.Obl.hs304_concrete_character_measures
