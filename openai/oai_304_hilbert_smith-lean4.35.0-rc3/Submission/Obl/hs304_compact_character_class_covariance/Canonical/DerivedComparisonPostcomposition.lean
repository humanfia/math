-- Adapted from LOT o004, session x0111, 3874ddf,
-- Submission/Obl/hs304_local_exclusion/DerivedComparisonPostcomposition.lean. Only the owned module/namespace prefix was changed.
import Submission.Obl.hs304_compact_character_class_covariance.Canonical.DerivedPushforwardCoherence

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! Postcomposition of a comparison formed from an arbitrary derived
morphism and the actual direct-image composition inverse. -/

namespace Submission.Obl.hs304_compact_character_class_covariance.Canonical.Sheaves

open CategoryTheory
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

variable (R : Type) [Ring R] {X Y Z W : TopCat.{0}}
  [HasDerivedCategory.{1} (CoeffSheaf R X)] [HasDerivedCategory.{1} (CoeffSheaf R Y)]
  [HasDerivedCategory.{1} (CoeffSheaf R Z)] [HasDerivedCategory.{1} (CoeffSheaf R W)]

/-- Applying another direct image commutes with the specified composite
comparison. The input morphism may be a derived unit or a canonical
coefficient map; it need not be invertible. -/
theorem pushforwardComparison_postcompose
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    (A : DerivedSheaves (R := R) Y) (B : DerivedSheaves (R := R) X)
    (u : A ⟶ (derivedPushforward (R := R) f).obj B) :
    (derivedPushforward (R := R) h).map
        ((derivedPushforward (R := R) g).map u ≫
          (derivedPushforwardCompIso R f g).inv.app B) ≫
        (derivedPushforwardCompIso R (f ≫ g) h).inv.app B =
      (derivedPushforwardCompIso R g h).inv.app A ≫
        ((derivedPushforward (R := R) (g ≫ h)).map u ≫
          (derivedPushforwardCompIso R f (g ≫ h)).inv.app B) := by
  let F := derivedPushforward (R := R) f
  let G := derivedPushforward (R := R) g
  let H := derivedPushforward (R := R) h
  let J := derivedPushforward (R := R) (g ≫ h)
  let c₁ := (derivedPushforwardCompIso R f g).app B
  let c₂ := (derivedPushforwardCompIso R (f ≫ g) h).app B
  let c₃ := (derivedPushforwardCompIso R g h).app (F.obj B)
  let c₄ := (derivedPushforwardCompIso R g h).app A
  let c₅ := (derivedPushforwardCompIso R f (g ≫ h)).app B
  have ha : H.map c₁.inv ≫ c₂.inv = c₃.inv ≫ c₅.inv :=
    derivedPushforwardCompIso_inv_assoc R f g h B
  have hn : H.map (G.map u) ≫ c₃.inv = c₄.inv ≫ J.map u :=
    (derivedPushforwardCompIso R g h).inv.naturality u
  change H.map (G.map u ≫ c₁.inv) ≫ c₂.inv = c₄.inv ≫ (J.map u ≫ c₅.inv)
  rw [H.map_comp]
  calc
    _ = H.map (G.map u) ≫ (H.map c₁.inv ≫ c₂.inv) := by simp only [Category.assoc]
    _ = H.map (G.map u) ≫ (c₃.inv ≫ c₅.inv) :=
      congrArg (fun v => H.map (G.map u) ≫ v) ha
    _ = (H.map (G.map u) ≫ c₃.inv) ≫ c₅.inv := by simp only [Category.assoc]
    _ = (c₄.inv ≫ J.map u) ≫ c₅.inv := congrArg (fun v => v ≫ c₅.inv) hn
    _ = _ := by simp only [Category.assoc]

end
end Submission.Obl.hs304_compact_character_class_covariance.Canonical.Sheaves
