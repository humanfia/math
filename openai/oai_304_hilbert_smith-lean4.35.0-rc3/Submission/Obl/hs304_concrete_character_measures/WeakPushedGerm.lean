import Submission.Obl.hs304_concrete_character_measures.NeighborhoodGhostIdeal
import Submission.Obl.hs304_compact_character_class_covariance.ModelPushGerm
import Submission.Obl.hs304_compact_character_class_covariance.StrongAmbientRoofs
import Submission.Obl.hs304_compact_character_class_covariance.TwistedProjectors
import Submission.Obl.hs304_compact_character_class_covariance.NativeSphereOpenScalar

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304DerivedSheaves
open Submission.Obl.hs304_compact_character_class_covariance
open Submission.Obl.hs304_proper_germ_quotient_identity
open Submission.Obl.hs304_compact_source_germ_calculus
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance weakPushedDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance weakPushedTests (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance weakPushedLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X Y : TestSpace) (t : C(C.Orbit, X.top)) (g : C(X.top, Y.top))
    [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit]
    [IsIso (C.kappa T X t)] [IsIso (C.kappa T Y (g.comp t))]
    (v : DualityFunctor.CompositionComparison
      (T.push (TestSpace.sphere (2 * j + 3)) X (C.testMap X t))
      (T.push X Y g) (T.push (TestSpace.sphere (2 * j + 3)) Y (C.testMap Y (g.comp t))))

local instance weakPushedTargetIso :
    IsIso ((derivedRestriction (TopCat.ofHom (punctureInclusion Y ((g.comp t) C.infinity)))
      (punctureInclusion_open Y ((g.comp t) C.infinity))).map
        (chartTargetModel T C X Y t g v)) :=
  chartTargetModel_actualPuncture_isIso T C X Y t g v

/-- The literal native projector conjugated by the actual global
composition defect. No self-adjointness premise is used. -/
def weakTwistedProjector (E : Set (CommGroup.primaryComponent Circle p)) :
    End (spectralForm T C Y (g.comp t)).obj :=
  (coreRestriction T Y ((g.comp t) C.infinity)).map
      (chartCompositionDefect T C X Y t g v).inv ≫
    nativeProjector T C Y (g.comp t) E ≫
      (coreRestriction T Y ((g.comp t) C.infinity)).map
        (chartCompositionDefect T C X Y t g v).hom

/-- The accepted global model pins this representative before evaluation. -/
theorem weakTwistedProjector_actual (E : Set (CommGroup.primaryComponent Circle p)) :
    germAmbient T Y (puncture Y ((g.comp t) C.infinity))
        (punctureInclusion Y ((g.comp t) C.infinity))
        (punctureInclusion_open Y ((g.comp t) C.infinity))
        (weakTwistedProjector T C X Y t g v E) =
      LocalModel.projector
        (derivedRestriction (TopCat.ofHom (punctureInclusion Y ((g.comp t) C.infinity)))
          (punctureInclusion_open Y ((g.comp t) C.infinity)))
        (chartTargetModel T C X Y t g v)
        ((derivedPush (TopCat.ofHom (g.comp t))).map
          ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).map
            (C.orbitProjector E))) := by
  let N := puncture Y ((g.comp t) C.infinity)
  let k := punctureInclusion Y ((g.comp t) C.infinity)
  let hk := punctureInclusion_open Y ((g.comp t) C.infinity)
  let R := derivedRestriction (TopCat.ofHom k) hk
  let d := chartCompositionDefect T C X Y t g v
  haveI := globalModelMap_actualPuncture_isIso T C Y (g.comp t)
  have h := germAmbient_conjugate T Y N k hk d (nativeProjector T C Y (g.comp t) E)
  refine h.trans ?_
  rw [nativeProjector_actual_global T C Y (g.comp t) E]
  exact (LocalModel.postcompose_iso R (globalModelMap T C Y (g.comp t))
    ((testInclusion Y.top).mapIso d) _).symm

/-- The global origin of the defect gives the actual cohomology comparison,
including for the original projectors before any correction. -/
theorem weakTwistedProjector_homology (E : Set (CommGroup.primaryComponent Circle p)) (q : ℤ) :
    (localInclusion (T.localData (puncture Y ((g.comp t) C.infinity))) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture Y ((g.comp t) C.infinity)).top) q).map
        (weakTwistedProjector T C X Y t g v E) =
      (localInclusion (T.localData (puncture Y ((g.comp t) C.infinity))) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture Y ((g.comp t) C.infinity)).top) q).map
          (nativeProjector T C Y (g.comp t) E) := by
  exact nativeSpherePush_germ_homology_conjugation_eq T Y (C.testMap Y (g.comp t))
    (puncture Y ((g.comp t) C.infinity)) (punctureInclusion Y ((g.comp t) C.infinity))
    (punctureInclusion_open Y ((g.comp t) C.infinity))
    (nativeCompositionDefect T (TestSpace.sphere (2 * j + 3)) X Y (C.testMap X t) g v.iso)
    (spherePlane T).obj (nativeProjector T C Y (g.comp t) E) q

-- This uses the generic accepted o216 pushed_model_germRep directly.
-- In contrast to o216's chartPushedProjector_germRep wrapper, the native
-- projectors here have no SpectralData or self-adjointness hypothesis.
/-- Pushing the original quotient projector has the twisted native germ
even when no exact spectral form has yet been constructed. -/
theorem weakPushedProjector_germRep (hg : IsClosedMap g)
    (U : Opens X.top) (V : Opens Y.top) (hb : t C.infinity ∈ U)
    (hUV : Set.MapsTo g U V) (Q : LocalizedTheory T X U) (R : LocalizedTheory T Y V)
    [hsQ : (supportIn T X U).IsTriangulated] [hsR : (supportIn T Y V).IsTriangulated]
    (G : Q.Germs) (K : Intermediates.QuotientPush T X Y g U V Q R)
    (E : Set (CommGroup.primaryComponent Circle p)) :
    GermRep T Y (Submission.Obl.hs304_compact_source_germ_calculus.openTestSpace Y V)
      (Submission.Obl.hs304_compact_source_germ_calculus.openTestInclusion Y V)
      (puncture Y ((g.comp t) C.infinity)) (punctureInclusion Y ((g.comp t) C.infinity))
      (punctureInclusion_open Y ((g.comp t) C.infinity)) R.projection.functor
      (R.projection.functor.map (v.iso.app (spherePlane T).obj).inv ≫
        quotientPushMap T X Y g U V Q R K
          (G.hom (t C.infinity) hb (totalForm T C X t).obj (totalForm T C X t).obj
            (nativeProjector T C X t E)) ≫
          R.projection.functor.map (v.iso.app (spherePlane T).obj).hom)
      (weakTwistedProjector T C X Y t g v E) := by
  let b := t C.infinity
  let A := (totalForm T C X t).obj
  let B := (totalForm T C Y (g.comp t)).obj
  let f := nativeProjector T C X t E
  let q := G.hom b hb A A f
  let m := globalModelMap T C X t
  let p₀ := (derivedPush (TopCat.ofHom t)).map
    ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).map (C.orbitProjector E))
  obtain ⟨N, l, hl, hN, M, s, z, hs, hd, ht, hq⟩ :=
    germHom_strongAmbientRoof T (germLocalization j T) X U Q G b hb A A f
  let i := punctureInclusion X b
  let hi := punctureInclusion_open X b
  let I := derivedRestriction (TopCat.ofHom i) hi
  let L := derivedRestriction (TopCat.ofHom l) hl
  let F := I ⋙ L
  let k := i.comp l
  let hk := hi.comp hl
  let H := derivedRestriction (TopCat.ofHom k) hk
  let e : F ≅ H := derivedRestrictionCompIso X (puncture X b) N i l hi hl
  haveI : IsIso (I.map m) := globalModelMap_actualPuncture_isIso T C X t
  haveI : IsIso (F.map m) := by change IsIso (L.map (I.map m)); infer_instance
  haveI : IsIso (H.map m) := (NatIso.isIso_map_iff e m).mp inferInstance
  have hdH : IsIso (H.map s.hom) := (NatIso.isIso_map_iff e s.hom).mp hd
  have htF : F.map z.hom = F.map s.hom ≫ LocalModel.projector F m p₀ := by
    rw [show germAmbient T X (puncture X b) i hi f = LocalModel.projector I m p₀ from
      nativeProjector_actual_global T C X t E, LocalModel.map_projector I L m p₀] at ht
    exact ht
  have htH := LocalModel.transfer_roof F (𝟭 _) H
    (Functor.rightUnitor F ≪≫ e) m p₀ s.hom z.hom htF
  have hpre : g ⁻¹' (V : Set Y.top)ᶜ ⊆ Set.range k := by
    intro x hx
    exact hN (fun hxu => hx (hUV hxu))
  have hb' : b ∉ Set.range k := by
    rintro ⟨x, hx⟩
    exact (l x).property hx
  let n := chartTargetModel T C X Y t g v
  let r := (derivedPush (TopCat.ofHom (g.comp t))).map
    ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).map (C.orbitProjector E))
  let c := (derivedPushforwardCompIso ℝ (TopCat.ofHom t) (TopCat.ofHom g)).symm.app
    ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).obj C.orbitCoefficient)
  let I' := derivedRestriction (TopCat.ofHom (punctureInclusion Y (g b)))
    (punctureInclusion_open Y (g b))
  haveI : IsIso (I'.map n) := chartTargetModel_actualPuncture_isIso T C X Y t g v
  have hrep := pushed_model_germRep T X Y g hg U V hUV Q R K N k hk hpre b hb'
    s z hs q hq m p₀ hdH htH B (v.iso.app (spherePlane T).obj) n r c
    (chartTargetModel_postcompose T C X Y t g v)
    (chartOrbitProjector_postcompose C X Y t g E)
  have ha : weakTwistedProjector T C X Y t g v E =
      ambientGermHom T Y (puncture Y (g b)) (punctureInclusion Y (g b))
        (punctureInclusion_open Y (g b)) (LocalModel.projector I' n r) := by
    exact (ambientGermHom_germAmbient T Y (puncture Y (g b)) (punctureInclusion Y (g b))
      (punctureInclusion_open Y (g b)) _).symm.trans
        (congrArg (ambientGermHom T Y (puncture Y (g b)) (punctureInclusion Y (g b))
          (punctureInclusion_open Y (g b))) (weakTwistedProjector_actual T C X Y t g v E))
  exact ha.symm ▸ hrep

/-- The pushed original projector, with its endpoint explicitly in the
target native quotient. -/
def weakPushedProjector
    (U : Opens X.top) (V : Opens Y.top) (hb : t C.infinity ∈ U)
    (Q : LocalizedTheory T X U) (R : LocalizedTheory T Y V)
    [hsQ : (supportIn T X U).IsTriangulated] [hsR : (supportIn T Y V).IsTriangulated]
    (G : Q.Germs) (K : Intermediates.QuotientPush T X Y g U V Q R)
    (E : Set (CommGroup.primaryComponent Circle p)) :
    End (R.projection.functor.obj (totalForm T C Y (g.comp t)).obj) :=
  R.projection.functor.map (v.iso.app (spherePlane T).obj).inv ≫
    quotientPushMap T X Y g U V Q R K
      (G.hom (t C.infinity) hb (totalForm T C X t).obj (totalForm T C X t).obj
        (nativeProjector T C X t E)) ≫
      R.projection.functor.map (v.iso.app (spherePlane T).obj).hom

/-- The actual pushed and target quotient projectors differ by a local
cohomology ghost. This statement needs no spectral self-adjointness. -/
theorem weakPushedProjector_difference_hasGhostNeighborhood (hg : IsClosedMap g)
    (U : Opens X.top) (V : Opens Y.top) (hb : t C.infinity ∈ U)
    (hUV : Set.MapsTo g U V) (Q : LocalizedTheory T X U) (R : LocalizedTheory T Y V)
    [hsQ : (supportIn T X U).IsTriangulated] [hsR : (supportIn T Y V).IsTriangulated]
    (G : Q.Germs) (G' : R.Germs) (K : Intermediates.QuotientPush T X Y g U V Q R)
    (E : Set (CommGroup.primaryComponent Circle p)) :
    HasGhostNeighborhood T Y V R (totalForm T C Y (g.comp t)).obj
      (weakPushedProjector T C X Y t g v U V hb Q R G K E -
        End.of (G'.hom ((g.comp t) C.infinity) (hUV hb)
          (totalForm T C Y (g.comp t)).obj (totalForm T C Y (g.comp t)).obj
          (nativeProjector T C Y (g.comp t) E))) := by
  let N := puncture Y ((g.comp t) C.infinity)
  let k := punctureInclusion Y ((g.comp t) C.infinity)
  let hk := punctureInclusion_open Y ((g.comp t) C.infinity)
  have hN : (V : Set Y.top)ᶜ ⊆ Set.range k := by
    intro y hy
    exact ⟨⟨y, fun hyb => hy (hyb ▸ hUV hb)⟩, rfl⟩
  have hN' : (Set.range
      (Submission.Obl.hs304_compact_source_germ_calculus.openTestInclusion Y V))ᶜ ⊆
        Set.range k := by
    simpa only [range_openTestInclusion] using hN
  have hrep := weakPushedProjector_germRep T C X Y t g v hg U V hb hUV Q R G K E
  have htarget := germHom_germRep T (germLocalization j T) Y V R G'
    ((g.comp t) C.infinity) (hUV hb) (totalForm T C Y (g.comp t)).obj
    (totalForm T C Y (g.comp t)).obj (nativeProjector T C Y (g.comp t) E)
  letI := R.projection.additive
  have hdiff := NeighborhoodRoofs.sub T (germLocalization j T) Y
    (Submission.Obl.hs304_compact_source_germ_calculus.openTestSpace Y V)
    (Submission.Obl.hs304_compact_source_germ_calculus.openTestInclusion Y V)
    (Submission.Obl.hs304_compact_source_germ_calculus.openTestInclusion_isOpenEmbedding Y V)
    N k hk hN' R.projection.functor (projection_isLocalization_openSupport T Y V R)
    hrep htarget
  refine ⟨N, k, hk, hN, (weakTwistedProjector T C X Y t g v E -
    End.of (nativeProjector T C Y (g.comp t) E)), hdiff, ?_⟩
  intro d
  rw [Functor.map_sub, weakTwistedProjector_homology T C X Y t g v E d, sub_self]

end
end Submission.Obl.hs304_concrete_character_measures
