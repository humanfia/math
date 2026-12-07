-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/CylinderEndpoint.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel.CylinderLift
import Submission.Obl.Piccirillo__matchProductTubesLocally.EndIsotopy

/-! Compact realization of the endpoint in meridional-cover coordinates. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally

open Set
open CylinderModel.CylinderLocalization (compact_cylinder_endpoint)

theorem compact_logspace_endpoint (H : unitInterval → LogSpace Circle ≃ₜ LogSpace Circle)
    (hc : Continuous (fun p : unitInterval × LogSpace Circle => H p.1 p.2))
    (hi : Continuous (fun p : unitInterval × LogSpace Circle => (H p.1).symm p.2))
    (h₀ : H 0 = Homeomorph.refl _) (K : Set (LogSpace Circle)) (hK : IsCompact K) :
    ∃ (g : LogSpace Circle ≃ₜ LogSpace Circle) (S : Set (LogSpace Circle)),
      IsCompact S ∧ EqOn g id Sᶜ ∧ EqOn g (H 1) K := by
  let a := AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero
  let e := a.prodCongr (Homeomorph.refl (ℝ × ℝ))
  let clip : C(ℝ,unitInterval) := ⟨projIcc 0 1 zero_le_one,continuous_projIcc⟩
  let J (t : ℝ) := (e.trans (H (clip t))).trans e.symm
  have fc : Continuous (fun p : ℝ × (AddCircle (1:ℝ) × ℝ × ℝ) => J p.1 p.2) :=
    e.symm.continuous.comp (hc.comp ((clip.continuous.comp continuous_fst).prodMk (e.continuous.comp continuous_snd)))
  have ic : Continuous (fun p : ℝ × (AddCircle (1:ℝ) × ℝ × ℝ) => (J p.1).symm p.2) :=
    e.symm.continuous.comp (hi.comp ((clip.continuous.comp continuous_fst).prodMk (e.continuous.comp continuous_snd)))
  have clip₀ : clip 0 = 0 := projIcc_left zero_le_one
  have clip₁ : clip 1 = 1 := projIcc_right zero_le_one
  have start (x) : J 0 x = x := by
    change e.symm ((H (clip 0)) (e x)) = x
    rw [clip₀,h₀]
    exact e.symm_apply_apply x
  obtain ⟨g,S,hS,fix,agree⟩ := compact_cylinder_endpoint J fc ic start (hK.image e.symm.continuous) 1
  refine ⟨(e.symm.trans g).trans e,e '' S,hS.image e.continuous,fun x hx => ?_,fun x hx => ?_⟩
  · change e (g (e.symm x)) = x
    rw [fix (fun h => hx ⟨_,h,e.apply_symm_apply x⟩)]
    exact e.apply_symm_apply x
  · change e (g (e.symm x)) = H 1 x
    rw [agree (mem_image_of_mem e.symm hx)]
    change e (e.symm (H (clip 1) (e (e.symm x)))) = H 1 x
    rw [e.apply_symm_apply,e.apply_symm_apply,clip₁]

end Submission.Obl.Piccirillo__matchProductTubesLocally
