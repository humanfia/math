import Submission.Obl.hs304_compact_cylinder_neutral.CorePreservationReduction
import Submission.Lib.HS304TestTopology.CanonicalConstants

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

/-- The accepted constant inverse-image iso has exactly the canonical
coefficient-one direct-image map as its ordinary adjunction mate. -/
theorem constantPullbackIso_mate {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℝ) f).homEquiv _ _
      (Submission.Obl.hs304_verdier_core_stability.constantPullbackIso f).hom =
        constantPushMap f := by
  let A := ModuleCat.of ℝ ℝ
  let adjY := constantSheafAdj (Opens.grothendieckTopology Y)
    (ModuleCat ℝ) (isTerminalTop (α := Opens Y))
  let adjX := constantSheafAdj (Opens.grothendieckTopology X)
    (ModuleCat ℝ) (isTerminalTop (α := Opens X))
  let adjF := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℝ) f
  let e : TopCat.Sheaf.pushforward (ModuleCat ℝ) f ⋙
      (sheafSections (Opens.grothendieckTopology Y) (ModuleCat ℝ)).obj (op ⊤) ≅
      (sheafSections (Opens.grothendieckTopology X) (ModuleCat ℝ)).obj (op ⊤) :=
    NatIso.ofComponents (fun F => F.obj.mapIso (eqToIso (by simp)).op) (by
      intro F G a
      exact (a.hom.naturality _).symm)
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app
    ((adjY.comp adjF).ofNatIsoRight e) adjX A
  rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv] at h
  change adjY.homEquiv _ _
      (adjF.homEquiv _ _
        (Submission.Obl.hs304_verdier_core_stability.constantPullbackIso f).hom) ≫
      e.hom.app (realConstant X) = adjX.unit.app A at h
  have hc : adjY.homEquiv A _ (constantPushMap f) =
      (realConstantUnit X).app (op ((Opens.map f).obj ⊤)) := by
    let H := (TopCat.Sheaf.pushforward (ModuleCat ℝ) f).obj (realConstant X)
    let V := (Functor.const (Opens Y)ᵒᵖ).obj A
    let t : V ⟶ H.obj := Functor.whiskerLeft (Opens.map f).op (realConstantUnit X)
    have ht : (sheafificationAdjunction (Opens.grothendieckTopology Y)
        (ModuleCat ℝ)).homEquiv V H (constantPushMap f) = t :=
      Equiv.apply_symm_apply _ _
    change (constantPresheafAdj (ModuleCat ℝ) (isTerminalTop (α := Opens Y))).homEquiv A H.obj
      ((sheafificationAdjunction (Opens.grothendieckTopology Y)
        (ModuleCat ℝ)).homEquiv V H (constantPushMap f)) = _
    rw [ht]
    rfl
  apply (adjY.homEquiv _ _).injective
  apply (cancel_mono (e.hom.app (realConstant X))).mp
  erw [h, hc]
  simp [adjX, constantSheafAdj, Adjunction.comp_unit_app,
    constantPresheafAdj, A, e, realConstantUnit]
  rfl

/-- Invertibility of the canonical ordinary constant map implies
invertibility of the actual inverse-image/direct-image unit on constants. -/
theorem constantPullback_unit_isIso_of_constantPush {X Y : TopCat.{0}} (f : X ⟶ Y)
    [IsIso (constantPushMap f)] :
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℝ) f).unit.app
      (realConstant Y)) := by
  have h := constantPullbackIso_mate f
  rw [Adjunction.homEquiv_apply] at h
  apply (isIso_comp_right_iff _ ((TopCat.Sheaf.pushforward (ModuleCat ℝ) f).map
    (Submission.Obl.hs304_verdier_core_stability.constantPullbackIso f).hom)).mp
  rw [h]
  infer_instance

end
end Submission.Obl.hs304_compact_cylinder_neutral
