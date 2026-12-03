-- Adapted from this LOT tree, obligation o202, session x0838, commit 30efcdd305b0, Submission/Obl/hs304_closed_ball_costalk_vanishing/SectionLocalization.lean.
import Submission.Obl.hs304_local_point_ball_models.NumericalBall.SupportedExt
import Submission.Obl.hs304_compact_source_bounded.SectionDimension

set_option autoImplicit false

namespace Submission.Obl.hs304_local_point_ball_models.NumericalBall

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

/-- Subtract a global cocycle and an extended punctured primitive to obtain
an actual primitive supported at the point. -/
theorem supported_primitive_of_lifted_puncture_class (X : TopCat.{0}) [T1Space X]
    (z : X) (I : CochainComplex (RealSheaf X) ℤ) (t : ℤ)
    (hfl : (I.X (t - 2)).IsFlasque)
    (s : (I.X t).obj.obj (op ⊤)) (a b : (I.X (t - 1)).obj.obj (op ⊤))
    (ha : (I.d (t - 1) t).hom.app (op ⊤) a = s)
    (hb : (I.d (t - 1) t).hom.app (op ⊤) b = 0)
    (v : (I.X (t - 2)).obj.obj (op (puncturedOpen X z)))
    (hv : (I.d (t - 2) (t - 1)).hom.app (op (puncturedOpen X z)) v =
      (I.X (t - 1)).obj.map (homOfLE (le_top : puncturedOpen X z ≤ ⊤)).op a -
      (I.X (t - 1)).obj.map (homOfLE (le_top : puncturedOpen X z ≤ ⊤)).op b) :
    ∃ u : (I.X (t - 1)).obj.obj (op ⊤),
      (I.d (t - 1) t).hom.app (op ⊤) u = s ∧
      (I.X (t - 1)).obj.map (homOfLE (le_top : puncturedOpen X z ≤ ⊤)).op u = 0 := by
  obtain ⟨w, hw⟩ : ∃ w : (I.X (t - 2)).obj.obj (op ⊤),
      (I.X (t - 2)).obj.map (homOfLE (le_top : puncturedOpen X z ≤ ⊤)).op w = v :=
    (ModuleCat.epi_iff_surjective _).mp (hfl.epi _) v
  refine ⟨a - b - (I.d (t - 2) (t - 1)).hom.app (op ⊤) w, ?_, ?_⟩
  · rw [map_sub, map_sub, ha, hb,
      Submission.Obl.hs304_compact_source_bounded.d_d]
    simp
  · rw [map_sub, map_sub,
      ← Submission.Obl.hs304_compact_source_bounded.d_res, hw, hv]
    abel

/-- Global acyclicity and surjectivity on punctured cohomology imply exactness
of the complex of actual point-supported sections. -/
theorem supported_sections_exact_of_global_and_puncture (X : TopCat.{0}) [T1Space X]
    (z : X) (I : CochainComplex (RealSheaf X) ℤ) (t : ℤ)
    (hfl : (I.X (t - 2)).IsFlasque)
    (hglobal : ∀ s : (I.X t).obj.obj (op ⊤),
      (I.d t (t + 1)).hom.app (op ⊤) s = 0 →
      ∃ a : (I.X (t - 1)).obj.obj (op ⊤), (I.d (t - 1) t).hom.app (op ⊤) a = s)
    (hpuncture : ∀ a : (I.X (t - 1)).obj.obj (op (puncturedOpen X z)),
      (I.d (t - 1) t).hom.app (op (puncturedOpen X z)) a = 0 →
      ∃ b : (I.X (t - 1)).obj.obj (op ⊤),
        (I.d (t - 1) t).hom.app (op ⊤) b = 0 ∧
        ∃ v : (I.X (t - 2)).obj.obj (op (puncturedOpen X z)),
          (I.d (t - 2) (t - 1)).hom.app (op (puncturedOpen X z)) v =
            a - (I.X (t - 1)).obj.map
              (homOfLE (le_top : puncturedOpen X z ≤ ⊤)).op b) :
    ∀ s : (I.X t).obj.obj (op ⊤),
      (I.d t (t + 1)).hom.app (op ⊤) s = 0 →
      (I.X t).obj.map (homOfLE (le_top : puncturedOpen X z ≤ ⊤)).op s = 0 →
      ∃ u : (I.X (t - 1)).obj.obj (op ⊤),
        (I.d (t - 1) t).hom.app (op ⊤) u = s ∧
        (I.X (t - 1)).obj.map (homOfLE (le_top : puncturedOpen X z ≤ ⊤)).op u = 0 := by
  intro s hs hsupp
  obtain ⟨a, ha⟩ := hglobal s hs
  have hres : (I.d (t - 1) t).hom.app (op (puncturedOpen X z))
      ((I.X (t - 1)).obj.map (homOfLE (le_top : puncturedOpen X z ≤ ⊤)).op a) = 0 := by
    rw [Submission.Obl.hs304_compact_source_bounded.d_res, ha, hsupp]
  obtain ⟨b, hb, v, hv⟩ := hpuncture _ hres
  exact supported_primitive_of_lifted_puncture_class X z I t hfl s a b ha hb v hv

end
end Submission.Obl.hs304_local_point_ball_models.NumericalBall
