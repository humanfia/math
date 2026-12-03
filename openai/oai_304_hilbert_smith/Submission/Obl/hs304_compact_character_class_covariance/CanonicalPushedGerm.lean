import Submission.Obl.hs304_compact_character_class_covariance.ModelPushGerm
import Submission.Obl.hs304_compact_character_class_covariance.StrongAmbientRoofs
import Submission.Obl.hs304_compact_character_class_covariance.TwistedProjectors
import Submission.Obl.hs304_compact_source_germ_calculus.GermFinal

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304DerivedSheaves
open Submission.Obl.hs304_compact_source_germ_calculus
open Submission.Obl.hs304_proper_germ_quotient_identity
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance canonicalPushedGermDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance canonicalPushedGermTests (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance canonicalPushedGermT2 (X : TestSpace) : T2Space X.top := testT2 X
local instance canonicalPushedGermCompact (X : CompactTest) : CompactSpace X.space.top := X.compact
local instance canonicalPushedGermLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The literal pushed source spectral quotient arrow is represented by
the canonical target projector conjugated by the global composition defect. -/
theorem chartPushedProjector_germRep {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X Y : CompactTest) (t : C(C.Orbit, X.space.top)) (g : C(X.space.top, Y.space.top))
    (S : SpectralData T C X.space t) (S' : SpectralData T C Y.space (g.comp t))
    (U : Opens X.space.top) (V : Opens Y.space.top) (hb : t C.infinity ∈ U)
    (hUV : Set.MapsTo g U V) (Q : LocalizedTheory T X.space U) (R : LocalizedTheory T Y.space V)
    [hsQ : (supportIn T X.space U).IsTriangulated] [hsR : (supportIn T Y.space V).IsTriangulated]
    (G : Q.Germs) (K : Intermediates.QuotientPush T X.space Y.space g U V Q R)
    (v : DualityFunctor.CompositionComparison
      (T.push (TestSpace.sphere (2 * j + 3)) X.space (C.testMap X.space t))
      (T.push X.space Y.space g)
      (T.push (TestSpace.sphere (2 * j + 3)) Y.space (C.testMap Y.space (g.comp t))))
    (E : Set (CommGroup.primaryComponent Circle p)) :
    GermRep T Y.space (openTestSpace Y.space V) (openTestInclusion Y.space V)
      (puncture Y.space ((g.comp t) C.infinity)) (punctureInclusion Y.space ((g.comp t) C.infinity))
      (punctureInclusion_open Y.space ((g.comp t) C.infinity)) R.projection.functor
      (R.projection.functor.map (v.iso.app (spherePlane T).obj).inv ≫
        quotientPushMap T X.space Y.space g U V Q R K
          (G.hom (t C.infinity) hb (totalForm T C X.space t).obj (totalForm T C X.space t).obj
            (S.projectors.projector E)) ≫
          R.projection.functor.map (v.iso.app (spherePlane T).obj).hom)
      (chartTwistedProjector T C X.space Y.space t g v S' E) := by
  letI := S.planeIso
  letI := S.orbitIso
  letI := S.collapseIso
  letI := S'.collapseIso
  let b := t C.infinity
  let A := (totalForm T C X.space t).obj
  let B := (totalForm T C Y.space (g.comp t)).obj
  let f := S.projectors.projector E
  let q := G.hom b hb A A f
  let m := globalModelMap T C X.space t
  let p₀ := (derivedPush (TopCat.ofHom t)).map
    ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).map (C.orbitProjector E))
  obtain ⟨N, l, hl, hN, M, s, z, hs, hd, ht, hq⟩ :=
    germHom_strongAmbientRoof T (germLocalization j T) X.space U Q G b hb A A f
  let i := punctureInclusion X.space b
  let hi := punctureInclusion_open X.space b
  let I := derivedRestriction (TopCat.ofHom i) hi
  let L := derivedRestriction (TopCat.ofHom l) hl
  let F := I ⋙ L
  let k := i.comp l
  let hk := hi.comp hl
  let H := derivedRestriction (TopCat.ofHom k) hk
  let e : F ≅ H := derivedRestrictionCompIso X.space (puncture X.space b) N i l hi hl
  haveI : IsIso (I.map m) := globalModelMap_actualPuncture_isIso T C X.space t
  haveI : IsIso (F.map m) := by
    change IsIso (L.map (I.map m))
    infer_instance
  haveI : IsIso (H.map m) := (NatIso.isIso_map_iff e m).mp (by infer_instance)
  have hdH : IsIso (H.map s.hom) := (NatIso.isIso_map_iff e s.hom).mp hd
  have hf : germAmbient T X.space (puncture X.space b) i hi f = LocalModel.projector I m p₀ := by
    dsimp only [f]
    rw [S.projector_eq E]
    exact nativeProjector_actual_global T C X.space t E
  have htF : F.map z.hom = F.map s.hom ≫ LocalModel.projector F m p₀ := by
    have h := ht
    rw [hf, LocalModel.map_projector I L m p₀] at h
    exact h
  have htH := LocalModel.transfer_roof F (𝟭 _) H
    (Functor.rightUnitor F ≪≫ e) m p₀ s.hom z.hom htF
  have hpre : g ⁻¹' (V : Set Y.space.top)ᶜ ⊆ Set.range k := by
    intro x hx
    apply hN
    intro hxu
    exact hx (hUV hxu)
  have hb' : b ∉ Set.range k := by
    rintro ⟨x, hx⟩
    exact (l x).property hx
  let n := chartTargetModel T C X.space Y.space t g v
  let r := (derivedPush (TopCat.ofHom (g.comp t))).map
    ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).map (C.orbitProjector E))
  let c := (derivedPushforwardCompIso ℝ (TopCat.ofHom t) (TopCat.ofHom g)).symm.app
    ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).obj C.orbitCoefficient)
  let I' := derivedRestriction (TopCat.ofHom (punctureInclusion Y.space (g b)))
    (punctureInclusion_open Y.space (g b))
  haveI : IsIso (I'.map n) := chartTargetModel_actualPuncture_isIso T C X.space Y.space t g v
  have hrep := pushed_model_germRep T X.space Y.space g g.continuous.isClosedMap
    U V hUV Q R K N k hk hpre b hb' s z hs q hq m p₀ hdH htH B
    (v.iso.app (spherePlane T).obj) n r c
    (chartTargetModel_postcompose T C X.space Y.space t g v)
    (chartOrbitProjector_postcompose C X.space Y.space t g E)
  have ha := congrArg
    (ambientGermHom T Y.space (puncture Y.space (g b)) (punctureInclusion Y.space (g b))
      (punctureInclusion_open Y.space (g b)))
    (chartTwistedProjector_actual T C X.space Y.space t g v S' E)
  have ha' : chartTwistedProjector T C X.space Y.space t g v S' E =
      ambientGermHom T Y.space (puncture Y.space (g b)) (punctureInclusion Y.space (g b))
        (punctureInclusion_open Y.space (g b)) (LocalModel.projector I' n r) :=
    (ambientGermHom_germAmbient T Y.space (puncture Y.space (g b))
      (punctureInclusion Y.space (g b)) (punctureInclusion_open Y.space (g b))
      (chartTwistedProjector T C X.space Y.space t g v S' E)).symm.trans ha
  exact ha'.symm ▸ hrep

end
end Submission.Obl.hs304_compact_character_class_covariance
