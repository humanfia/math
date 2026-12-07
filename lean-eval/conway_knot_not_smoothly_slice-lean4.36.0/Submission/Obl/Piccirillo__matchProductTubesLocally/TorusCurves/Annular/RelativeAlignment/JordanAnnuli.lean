-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Annular/RelativeAlignment/JordanAnnuli.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.JordanClosed
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.RelativeAlignment.PlanarAnnulus
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.RelativeAlignment.PlanarCoordinates
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.Annulus
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.RoundDiskExtension
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.Theta
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.CirclePosition.CrosscutRegions
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.CirclePosition.JordanDisk

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.RelativeAlignment
open Set Metric
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies
open Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.CirclePosition
open Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_grid_relative_disjoint_alignment.jordan_round_outer_annulus, obligation o211, Submission/Obl/hs_grid_relative_disjoint_alignment/JordanAnnuli.lean:12-93, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_grid_relative_disjoint_alignment | open Set Metric Schoenflies | open Submission.Obl.hs_surface_circle_finite_position | open Submission.Obl.hs_sphere_graph_isotopy
/-- The shell between an arbitrary Jordan disk and a containing round disk
is an embedded annulus with the prescribed boundary carriers. -/
theorem jordan_round_outer_annulus {J : Set Plane} (hJ : IsJordanCurve J)
    (hfull : jordanRegion J ⊆ ball 0 2) :
    ∃ a : C(Circle × unitInterval, Plane), Function.Injective a ∧
      range a = closedBall 0 2 \ inside J ∧
      range (fun z => a (z, 0)) = J ∧
      range (fun z => a (z, 1)) = sphere 0 2 := by
  obtain ⟨f, hfJ, hfI, _⟩ :=
    Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.CirclePosition.exists_homeomorph_sphere hJ
  have hfs : f.symm '' sphere 0 1 = J := by rw [← hfJ]; simp [image_image]
  have hfb : f.symm '' ball 0 1 = inside J := by rw [← hfI]; simp [image_image]
  have hfc : f.symm '' closedBall 0 1 = jordanRegion J := by
    rw [← sphere_union_ball, image_union, hfs, hfb]
    rfl
  obtain ⟨e, he, heb⟩ := exists_round_disk_extension f.symm 2 (by norm_num)
    (by rwa [hfc])
  let R : C(Circle × unitInterval, closedBall (0 : Plane) 2) :=
    ⟨fun p => ⟨roundAnnulusMap p, mem_closedBall_zero_iff.mpr (by
      rw [norm_roundAnnulusMap]; linarith [p.2.property.2])⟩, by fun_prop⟩
  let a : C(Circle × unitInterval, Plane) :=
    ⟨fun p => (e (R p) : Plane), by fun_prop⟩
  have ha (p) : a p = (e (R p) : Plane) := rfl
  have hR (p) : (R p : Plane) = roundAnnulusMap p := rfl
  have hai : Function.Injective a := by
    intro p q heq
    exact roundAnnulusMap_injective (congrArg Subtype.val (e.injective (Subtype.ext heq)))
  have hinside (x : closedBall (0 : Plane) 2) :
      (e x : Plane) ∈ inside J ↔ (x : Plane) ∈ ball 0 1 := by
    rw [← hfb]
    constructor
    · rintro ⟨y, hy, hye⟩
      have hyc : y ∈ closedBall (0 : Plane) 1 := ball_subset_closedBall hy
      have hh := he y hyc
      have hxy : (x : Plane) = y := congrArg Subtype.val (e.injective (Subtype.ext (hh.trans hye))) |>.symm
      simpa [hxy] using hy
    · intro hx
      exact ⟨x, hx, (he x (ball_subset_closedBall hx)).symm⟩
  have hrange : range a = closedBall 0 2 \ inside J := by
    apply Subset.antisymm
    · rintro _ ⟨p, rfl⟩
      refine ⟨(e (R p)).property, ?_⟩
      intro hin
      have hn := mem_ball_zero_iff.mp ((hinside (R p)).mp hin)
      rw [hR, norm_roundAnnulusMap] at hn
      linarith [p.2.property.1]
    · rintro x ⟨hx, hn⟩
      let y := e.symm ⟨x, hx⟩
      have hye : (e y : Plane) = x := congrArg Subtype.val (e.apply_symm_apply _)
      have hy1 : 1 ≤ ‖(y : Plane)‖ := by
        by_contra h
        have hin := (hinside y).mpr (mem_ball_zero_iff.mpr (lt_of_not_ge h))
        exact hn (hye ▸ hin)
      have hy2 : ‖(y : Plane)‖ ≤ 2 := mem_closedBall_zero_iff.mp y.property
      obtain ⟨p, hp⟩ := range_roundAnnulusMap.symm ▸ (show (y : Plane) ∈ RoundAnnulus from ⟨hy1, hy2⟩)
      refine ⟨p, ?_⟩
      have hRy : R p = y := Subtype.ext hp
      change (e (R p) : Plane) = x
      rw [hRy, hye]
  refine ⟨a, hai, hrange, ?_, ?_⟩
  · have he0 (z : Circle) : a (z, 0) = f.symm (roundAnnulusMap (z, 0)) :=
      he _ (mem_closedBall_zero_iff.mpr (by simp))
    rw [show (fun z => a (z, 0)) = (fun z => f.symm (roundAnnulusMap (z, 0))) from funext he0]
    change range (f.symm ∘ (fun z => roundAnnulusMap (z, 0))) = J
    rw [range_comp, range_roundAnnulusMap_level]
    simpa using hfs
  · apply Subset.antisymm
    · rintro _ ⟨z, rfl⟩
      exact (heb (R (z, 1))).mp (mem_sphere_zero_iff_norm.mpr (by norm_num [hR]))
    · intro x hx
      let y := e.symm ⟨x, sphere_subset_closedBall hx⟩
      have hye : (e y : Plane) = x := congrArg Subtype.val (e.apply_symm_apply _)
      have hy : (y : Plane) ∈ sphere (0 : Plane) 2 :=
        (heb y).mpr (hye.symm ▸ hx)
      have hy' : (y : Plane) ∈ range (fun z => roundAnnulusMap (z, 1)) := by
        rw [range_roundAnnulusMap_level]
        convert hy using 1; norm_num
      obtain ⟨z, hz⟩ := hy'
      refine ⟨z, ?_⟩
      change (e (R (z, 1)) : Plane) = x
      have hRy : R (z, 1) = y := Subtype.ext hz
      rw [hRy, hye]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_grid_relative_disjoint_alignment.nested_jordan_annulus, obligation o211, Submission/Obl/hs_grid_relative_disjoint_alignment/JordanAnnuli.lean:95-137, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_grid_relative_disjoint_alignment | open Set Metric Schoenflies | open Submission.Obl.hs_surface_circle_finite_position | open Submission.Obl.hs_sphere_graph_isotopy
/-- A nested pair of Jordan disks bounds a closed annulus. -/
theorem nested_jordan_annulus {J D : Set Plane} (hJ : IsJordanCurve J)
    (hD : IsJordanCurve D) (hsub : jordanRegion J ⊆ inside D) :
    ∃ a : C(Circle × unitInterval, Plane), Function.Injective a ∧
      range a = jordanRegion D \ inside J ∧
      range (fun z => a (z, 0)) = J ∧ range (fun z => a (z, 1)) = D := by
  obtain ⟨f, hfD, hfI, _⟩ :=
    Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.CirclePosition.exists_homeomorph_sphere hD
  let scale : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num)
  let T := f.trans scale
  have hTD : T '' D = sphere (0 : Plane) 2 := by
    change (fun x => scale (f x)) '' D = _
    rw [← image_image (⇑scale) (⇑f), hfD]
    exact image_scale_sphere (by norm_num : (0 : ℝ) < 2)
  have hTI : T '' inside D = ball (0 : Plane) 2 := by
    change (fun x => scale (f x)) '' inside D = _
    rw [← image_image (⇑scale) (⇑f), hfI]
    exact image_scale_ball (by norm_num : (0 : ℝ) < 2)
  have hTR : T '' jordanRegion D = closedBall (0 : Plane) 2 := by
    rw [jordanRegion, image_union, hTD, hTI, sphere_union_ball]
  have hTJ : IsJordanCurve (T '' J) :=
    Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.isJordanCurve_image hJ T
  have hTJsub : jordanRegion (T '' J) ⊆ ball (0 : Plane) 2 := by
    rw [← image_jordanRegion, ← hTI]
    exact image_mono hsub
  obtain ⟨a, ha, har, ha0, ha1⟩ := jordan_round_outer_annulus hTJ hTJsub
  let b : C(Circle × unitInterval, Plane) := (T.symm : C(Plane, Plane)).comp a
  have hpullC : T.symm '' closedBall (0 : Plane) 2 = jordanRegion D := by
    rw [← hTR]
    simp [image_image]
  have hpullJ : T.symm '' inside (T '' J) = inside J := by
    rw [← Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.CirclePosition.image_inside]
    simp [image_image]
  have hbr : range b = jordanRegion D \ inside J := by
    change range (T.symm ∘ a) = _
    rw [range_comp, har, image_sdiff T.symm.injective, hpullC, hpullJ]
  refine ⟨b, T.symm.injective.comp ha, hbr, ?_, ?_⟩
  · change range (T.symm ∘ (fun z => a (z, 0))) = _
    rw [range_comp, ha0]
    simp [image_image]
  · change range (T.symm ∘ (fun z => a (z, 1))) = _
    rw [range_comp, ha1, ← hTD]
    simp [image_image]

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.RelativeAlignment

