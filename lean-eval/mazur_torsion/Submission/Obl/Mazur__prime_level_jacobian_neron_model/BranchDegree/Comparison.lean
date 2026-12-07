-- Adapted from this LOT tree, o098/x0233 at 684c902, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/BranchDegree/Comparison.lean.
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree.GeometricDegree
import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.CurveEuler
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Submission.Lib.CurvePicard CurveDivisors Submission.Lib.AbelFiberDegree
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five FrameSections
open Submission.Obl.Mazur__hecke_field_factor_rational_point_height
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
private theorem degree_from_index {X A : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [NoetherianSpace X]
    {k : Type u} [Field k] [IsAlgClosed k] {s : X ⟶ Spec (.of k)} [SmoothOfRelativeDimension 1 s]
    (P Q : PencilCover s) (j : X ⟶ A) (L : Picard.Group A) :
    (lineDegree (dvr_curve_point s) Q (Picard.pull j L)).toAdd =
      (differential P (pullFrames j (classFrames (1 : Picard.Group A)))).index -
      (differential P (pullFrames j (classFrames L))).index := by
  let d := dvr_curve_point s
  obtain ⟨D,hD⟩ := lineClass_surjective d (Picard.pull j L)
  have frame (M : Picard.Group A) : (QuotientGroup.mk (pullFrames j (classFrames M)) : Picard.Group X) = Picard.pull j M :=
    congrArg (Picard.pull j) (classFrames_class M)
  have he : weilEuler d D.toAdd P = (differential P (pullFrames j (classFrames L))).index :=
    CurveEuler.congr_frames P ((weilFrames_class d D.toAdd).trans (hD.trans (frame L).symm))
  have h₀ : weilEuler d 0 P = (differential P (pullFrames j (classFrames (1 : Picard.Group A)))).index := by
    apply CurveEuler.congr_frames P
    rw [weilFrames_class,frame,map_one]
    exact (lineClass d).map_one
  have check := euler_degree d D.toAdd P
  rw [he,h₀] at check
  have deg := (congrArg (fun x ↦ (lineDegree d Q x).toAdd) hD).symm.trans (degree_lineClass d Q D.toAdd)
  exact deg.trans (by omega)
theorem degree_under_iso {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [NoetherianSpace X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [NoetherianSpace Y]
    {k : Type u} [Field k] [IsAlgClosed k] {s : X ⟶ Spec (.of k)} {t : Y ⟶ Spec (.of k)}
    [SmoothOfRelativeDimension 1 s] [SmoothOfRelativeDimension 1 t]
    (P : PencilCover s) (Q : PencilCover t) (j : Y ⟶ X) [IsIso j] (w : j ≫ s = t) (L : Picard.Group X) :
    lineDegree (dvr_curve_point t) Q (Picard.pull j L) = lineDegree (dvr_curve_point s) P L := by
  have b : baseMap k k = 𝟙 _ := Spec.map_id _
  have H : IsPullback j t s (baseMap k k) := b ▸ IsPullback.of_horiz_isIso ⟨w.trans (Category.comp_id t).symm⟩
  have G : IsPullback (𝟙 X) s s (baseMap k k) := b ▸ IsPullback.of_horiz_isIso ⟨by simp⟩
  have index (e : Frames X) :
      (differential (P.baseChange H) (pullFrames j e)).index =
      (differential (P.baseChange G) (pullFrames (𝟙 X) e)).index :=
    (CurveEuler.baseChange_index H P e).trans (CurveEuler.baseChange_index G P e).symm
  have h := degree_from_index (P.baseChange H) Q j L
  have g := degree_from_index (P.baseChange G) P (𝟙 X) L
  rw [index,index] at h
  rw [Picard.pull_id_apply] at g
  exact h.trans g.symm
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree
