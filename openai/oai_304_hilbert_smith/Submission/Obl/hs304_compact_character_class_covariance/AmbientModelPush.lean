import Submission.Obl.hs304_compact_character_class_covariance.OpenFactorization
import Submission.Obl.hs304_compact_character_class_covariance.LocalModel

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance ambientModelPushDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- Push one actual source model roof to one target neighborhood covering
the entire prescribed subset. Naturality of open factorization and the
global model square identify its target operator. -/
theorem exists_push_model_roof_neighborhood
    (X Y N : TestSpace) (g : C(X.top, Y.top)) (hg : IsClosedMap g)
    (k : C(N.top, X.top)) (hk : IsOpenEmbedding k)
    (K : Set Y.top) (hK : g ⁻¹' K ⊆ Set.range k) (b : X.top) (hb : b ∉ Set.range k)
    {M A O : Ambient X.top} (s t : M ⟶ A) (m : O ⟶ A) (p : End O)
    {B P : Ambient Y.top} (n : P ⟶ B) (q : End P)
    (u : (derivedPush (TopCat.ofHom g)).obj A ≅ B)
    (c : (derivedPush (TopCat.ofHom g)).obj O ≅ P)
    (hm : (derivedPush (TopCat.ofHom g)).map m ≫ u.hom = c.hom ≫ n)
    (hp : (derivedPush (TopCat.ofHom g)).map p ≫ c.hom = c.hom ≫ q)
    [hsm : IsIso ((derivedRestriction (TopCat.ofHom k) hk).map m)]
    (hs : IsIso ((derivedRestriction (TopCat.ofHom k) hk).map s))
    (ht : (derivedRestriction (TopCat.ofHom k) hk).map t =
      (derivedRestriction (TopCat.ofHom k) hk).map s ≫
        LocalModel.projector (derivedRestriction (TopCat.ofHom k) hk) m p) :
    ∃ V : Opens Y.top, K ⊆ V ∧ g b ∉ V ∧
      IsIso ((derivedPush (TopCat.ofHom g) ⋙ restrictTo V).map s) ∧
      ∃ hn : IsIso ((restrictTo V).map n),
        letI := hn
        (derivedPush (TopCat.ofHom g) ⋙ restrictTo V).map t ≫ (restrictTo V).map u.hom =
          ((derivedPush (TopCat.ofHom g) ⋙ restrictTo V).map s ≫ (restrictTo V).map u.hom) ≫
            LocalModel.projector (restrictTo V) n q := by
  let V := roofTargetOpen (TopCat.ofHom g) hg ⟨Set.range k, hk.isOpen_range⟩
  have hV : K ⊆ V := by
    intro y hy x hx
    apply hK
    change g x ∈ K
    rw [show g x = y from hx]
    exact hy
  have hbV : g b ∉ V := by
    intro h
    exact hb (h rfl)
  have hpre : g ⁻¹' (V : Set Y.top) ⊆ Set.range k := by
    intro x hx
    exact hx rfl
  let F := derivedRestriction (TopCat.ofHom k) hk
  let R := restrictTo V
  let H := derivedPush (TopCat.ofHom g) ⋙ R
  let J := derivedRestriction
    (TopCat.ofHom (openRangeLift X N k hk ((Opens.map (TopCat.ofHom g)).obj V) hpre))
    (openRangeLift_isOpenEmbedding X N k hk ((Opens.map (TopCat.ofHom g)).obj V) hpre) ⋙
      derivedPush (restrictedProjection (TopCat.ofHom g) V)
  let e : H ≅ F ⋙ J := pushRestrictionFactorIso X Y N g k hk V hpre
  haveI : IsIso (H.map m) := (NatIso.isIso_map_iff e m).mpr
    (show IsIso ((F ⋙ J).map m) by change IsIso (J.map (F.map m)); infer_instance)
  have hsH : IsIso (H.map s) := by
    letI := hs
    exact (NatIso.isIso_map_iff e s).mpr
      (show IsIso ((F ⋙ J).map s) by change IsIso (J.map (F.map s)); infer_instance)
  have htH := LocalModel.transfer_roof F J H e.symm m p s t ht
  have hmR : H.map m ≫ R.map u.hom = R.map c.hom ≫ R.map n := by
    change R.map ((derivedPush (TopCat.ofHom g)).map m) ≫ R.map u.hom = _
    simpa only [R.map_comp] using congrArg R.map hm
  have hpR : H.map p ≫ R.map c.hom = R.map c.hom ≫ R.map q := by
    change R.map ((derivedPush (TopCat.ofHom g)).map p) ≫ R.map c.hom = _
    simpa only [R.map_comp] using congrArg R.map hp
  have hn : R.map n = (R.mapIso c).inv ≫ H.map m ≫ (R.mapIso u).hom := by
    change R.map n = R.map c.inv ≫ (H.map m ≫ R.map u.hom)
    rw [hmR]
    simp only [Iso.inv_hom_id_map_assoc]
  have hnR : IsIso (R.map n) := by
    rw [hn]
    infer_instance
  letI := hnR
  have hi := LocalModel.conjugate_intertwine (H.map m) (R.map n) (H.map p) (R.map q)
    (R.mapIso u) (R.mapIso c) hmR hpR
  change LocalModel.projector H m p ≫ R.map u.hom =
    R.map u.hom ≫ LocalModel.projector R n q at hi
  refine ⟨V, hV, hbV, hsH, hnR, ?_⟩
  change H.map t ≫ R.map u.hom = (H.map s ≫ R.map u.hom) ≫ LocalModel.projector R n q
  rw [htH]
  simp only [Category.assoc]
  rw [hi]

end
end Submission.Obl.hs304_compact_character_class_covariance
