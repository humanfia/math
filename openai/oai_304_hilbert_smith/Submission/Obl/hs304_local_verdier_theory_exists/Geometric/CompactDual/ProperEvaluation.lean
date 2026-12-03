-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/ProperEvaluation.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.ProperFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

variable {K : Type} [Field K] {X Y : TopCat.{0}} [T2Space X] [T2Space Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y]

local instance properEvaluationDualFlasque (Z : TopCat.{0}) [T2Space Z] [LocallyCompactSpace Z]
    (F : Z.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F] :
    TopCat.Sheaf.IsFlasque (compactDualSheaf F) := compactDualSheaf_isFlasque F

theorem compactBidualValue_proper (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] (q : X ⟶ Y) (hq : IsProperMap q)
    (V : Opens Y) (s : F.obj.obj (op ((Opens.map q).obj V)))
    (t : compactSections
      (compactDualSheaf ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).obj F)) V) :
    compactBidualValue ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).obj F) V s t =
      compactBidualValue F ((Opens.map q).obj V) s
        (properCompactSectionsEquiv (compactDualSheaf F) q hq V
          (compactSectionsMap (compactDualSheafProperIso F q hq).hom V t)) := by
  let G := (TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).obj F
  let a := (compactDualSheafProperIso F q hq).hom
  let u := properCompactSectionsEquiv (compactDualSheaf F) q hq V (compactSectionsMap a V t)
  obtain ⟨C, hC, hCV, htC⟩ := t.property
  have huC : u.val ∈ sectionsSupportedIn (compactDualSheaf F) ((Opens.map q).obj V) (q ⁻¹' C) :=
    sectionsSupportedIn_of_push (compactDualSheaf F) q V C hC.isClosed
      (sectionsSupportedIn_map a V C htC)
  obtain ⟨b, W, hWV, hCW, hb⟩ := exists_compactSection_cutoff G V C hC hCV s
  have hbF : (F.obj.map ((Opens.map q).map (homOfLE hWV)).op).hom
      (properCompactSectionsEquiv F q hq V b).val =
        (F.obj.map ((Opens.map q).map (homOfLE hWV)).op).hom s := hb
  rw [compactBidualValue_eq G V s t C hC hCV htC b W hWV hCW hb,
    compactBidualValue_eq F ((Opens.map q).obj V) s u (q ⁻¹' C)
      (hq.isCompact_preimage hC) (fun x hx => hCV hx) huC
      (properCompactSectionsEquiv F q hq V b) ((Opens.map q).obj W)
      ((Opens.map q).map (homOfLE hWV)).le (fun x hx => hCW hx) hbF]
  rfl

/-- The actual proper comparison intertwines the actual compact-cutoff bidual
evaluation, with no independently chosen rescaling. -/
theorem compactBidualEvaluation_proper (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] (q : X ⟶ Y) (hq : IsProperMap q) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).map (compactBidualEvaluation F) ≫
        (compactDualSheafProperIso (compactDualSheaf F) q hq).inv ≫
        compactDualSheafMap (compactDualSheafProperIso F q hq).hom =
      compactBidualEvaluation ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).obj F) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply LinearMap.ext
  intro t
  exact (compactBidualValue_proper F q hq V.unop s t).symm

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
