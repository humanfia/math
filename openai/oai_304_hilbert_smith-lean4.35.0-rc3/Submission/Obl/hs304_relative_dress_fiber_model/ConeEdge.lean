import Mathlib.Algebra.Homology.HomotopyCofiber
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.QuasiIso

namespace Submission.Obl.hs304_relative_dress_fiber_model
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type*} [Category* C] [Abelian C]
  {F G : ChainComplex C ℕ} (φ : F ⟶ G)

private lemma coneEdgeRel (j : ℕ) : (ComplexShape.down ℕ).Rel (j+1) j := rfl

-- The biproduct identity is the one used in x0334's Cone.lean.
private lemma coneEdgeId (j : ℕ) :
    𝟙 ((homotopyCofiber φ).X (j+1)) =
      homotopyCofiber.fstX φ (j+1) j (coneEdgeRel j) ≫
        homotopyCofiber.inlX φ j (j+1) (coneEdgeRel j) +
      homotopyCofiber.sndX φ (j+1) ≫ homotopyCofiber.inrX φ (j+1) := by
  apply homotopyCofiber.ext_to_X φ (j+1) j (coneEdgeRel j) <;> simp

private def coneFstIso (j : ℕ) (hG : IsZero (G.X (j+1))) :
    (homotopyCofiber φ).X (j+1) ≅ F.X j where
  hom := homotopyCofiber.fstX φ (j+1) j (coneEdgeRel j)
  inv := homotopyCofiber.inlX φ j (j+1) (coneEdgeRel j)
  hom_inv_id := by
    have h := coneEdgeId φ j
    rw [hG.eq_of_tgt (homotopyCofiber.sndX φ (j+1)) 0] at h
    simpa using h.symm
  inv_hom_id := by simp

private def coneEdgeScMap :
    (homotopyCofiber φ).sc' 2 1 0 ⟶ F.sc' 1 0 0 where
  τ₁ := -homotopyCofiber.fstX φ 2 1 (coneEdgeRel 1)
  τ₂ := homotopyCofiber.fstX φ 1 0 (coneEdgeRel 0)
  τ₃ := 0
  comm₁₂ := by
    change _ ≫ F.d 1 0 = (homotopyCofiber φ).d 2 1 ≫ _
    simpa only [homotopyCofiber_d, Preadditive.neg_comp] using
      (homotopyCofiber.d_fstX φ 2 1 0 (coneEdgeRel 1) (coneEdgeRel 0)).symm
  comm₂₃ := by
    change _ ≫ F.d 0 0 = _ ≫ (0 : _ ⟶ _)
    rw [F.shape 0 0 (by simp), comp_zero, comp_zero]

/-- If the target chain complex is pointwise zero, the first homology
of its homotopy cofiber is the zeroth homology of the source. -/
noncomputable def homotopyCofiber_homologyOneIso (hG : ∀ j, IsZero (G.X j)) :
    (homotopyCofiber φ).homology 1 ≅ F.homology 0 := by
  have hZ : IsZero ((homotopyCofiber φ).X 0) :=
    (hG 0).of_iso (homotopyCofiber.XIso φ 0 (by simp))
  haveI : IsIso (coneEdgeScMap φ).τ₁ := by
    let e := coneFstIso φ 1 (hG 2)
    let en : (homotopyCofiber φ).X 2 ≅ F.X 1 :=
      { hom := -e.hom, inv := -e.inv
        hom_inv_id := by simp
        inv_hom_id := by simp }
    exact en.isIso_hom
  haveI : IsIso (coneEdgeScMap φ).τ₂ := by
    change IsIso (coneFstIso φ 0 (hG 1)).hom
    infer_instance
  haveI : Mono (coneEdgeScMap φ).τ₃ := hZ.mono _
  exact (homotopyCofiber φ).homologyIsoSc' 2 1 0 (by simp) (by simp) ≪≫
    asIso (ShortComplex.homologyMap (coneEdgeScMap φ)) ≪≫
      (F.homologyIsoSc' 1 0 0 (by simp) (by simp)).symm
end
end Submission.Obl.hs304_relative_dress_fiber_model
