-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/FramedEvaluation.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.FramedCoordinates

/-! Smooth ambient evaluation and a smooth inverse on the physical unit-angle
part of a zero framing, in complex coordinates. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Metric Topology LeanEval.KnotTheory
open Submission.Lib.KnotTrace (Plane attach IsZeroFraming radius)
open Submission.Lib.MeridianModels (Tube)
open Submission.Obl.Piccirillo__compressZeroFramingInCollar (tubeDomain collar collar_open tubeDomain_subset tube_coordinates attach_unit)
open Submission.Obl.Piccirillo__existsCollaredSliceDisk (mem_circle)
open Submission.Obl.Piccirillo__normalSectionOfZeroFraming (radius_norm)
open Submission.Lib.RoundTubeGeometry (squareRound squareRound_source polarChart squareAngle)
open Submission.Lib.SquareTubeGeometry (squareChart)
open scoped ContDiff

def complexParameters : (ℂ × ℂ) ≃L[ℝ] (Plane × Plane) :=
  Complex.equivRealProdCLM.prodCongr Complex.equivRealProdCLM

def framedEval (t : Tube) (p : ℂ × ℂ) : R3 := (attach t (complexParameters p)).1

theorem framed_parameter_domain {p : ℂ × ℂ} (unit : ‖p.1‖ = 1) (small : ‖p.2‖ < 2) :
    complexParameters p ∈ tubeDomain := by
  constructor
  · apply mem_circle.mpr
    rw [radius_norm]
    exact (congrArg norm (Complex.equivRealProdCLM.symm_apply_apply p.1)).trans unit
  · change radius (Complex.equivRealProdCLM p.2) < 2
    rwa [radius_norm,Complex.equivRealProdCLM.symm_apply_apply]

theorem framedEval_eq (t : Tube) {p : ℂ × ℂ} (unit : ‖p.1‖ = 1) :
    framedEval t p = t (complexParameters p) := by
  have u : (complexParameters p).1 ∈ circle1 := by
    apply mem_circle.mpr
    rw [radius_norm]
    exact (congrArg norm (Complex.equivRealProdCLM.symm_apply_apply p.1)).trans unit
  exact congrArg Prod.fst (attach_unit t u (complexParameters p).2)

theorem framedEval_smoothAt {J : Knot} {t : Tube} (ht : IsZeroFraming J t)
    {p : ℂ × ℂ} (unit : ‖p.1‖ = 1) (small : ‖p.2‖ < 2) : ContDiffAt ℝ ∞ (framedEval t) p :=
  ((ht.1.contDiffAt (collar_open.mem_nhds (tubeDomain_subset (framed_parameter_domain unit small)))).comp
    p complexParameters.contDiff.contDiffAt).fst

theorem framedEval_inverse {J : Knot} {t : Tube} (ht : IsZeroFraming J t) :
    ∃ q : R3 → ℂ × ℂ, ∀ p : ℂ × ℂ, ‖p.1‖ = 1 → ‖p.2‖ < 2 →
      q (framedEval t p) = p ∧ ContDiffAt ℝ ∞ q (framedEval t p) := by
  obtain ⟨_,q,hq,hqt⟩ := tube_coordinates ht
  refine ⟨complexParameters.symm ∘ q,fun p unit small => ?_⟩
  rw [framedEval_eq t unit]
  have inside := framed_parameter_domain unit small
  exact ⟨(congrArg complexParameters.symm (hqt inside)).trans (complexParameters.symm_apply_apply p),
    complexParameters.symm.contDiff.contDiffAt.comp _ (hq _ (mem_image_of_mem _ inside))⟩

theorem framedEval_core {J : Knot} {t : Tube} (ht : IsZeroFraming J t) :
    range (fun z : Circle => framedEval t ((z:ℂ),0)) = range J.curve := by
  rw [← ht.2.2.2.1]
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    have hz := framed_parameter_domain (p := ((z:ℂ),(0:ℂ))) (Circle.norm_coe z) (by norm_num)
    refine ⟨_,hz.1,?_⟩
    have e : ((complexParameters ((z:ℂ),0)).1,(0:Plane)) = complexParameters ((z:ℂ),0) :=
      Prod.ext rfl (map_zero Complex.equivRealProdCLM).symm
    exact (congrArg t e).trans (framedEval_eq t (p := ((z:ℂ),0)) (Circle.norm_coe z)).symm
  · rintro ⟨u,hu,rfl⟩
    let z : Circle := ⟨Complex.equivRealProdCLM.symm u,mem_sphere_zero_iff_norm.mpr
      ((radius_norm u).symm.trans (mem_circle.mp hu))⟩
    refine ⟨z,?_⟩
    have e : complexParameters ((z:ℂ),0) = (u,0) :=
      Prod.ext (Complex.equivRealProdCLM.apply_symm_apply u) (map_zero Complex.equivRealProdCLM)
    exact (framedEval_eq t (p := ((z:ℂ),0)) (Circle.norm_coe z)).trans (congrArg t e)

theorem squareRound_read_angle {k : ℝ} (hk : 0 < k) (hk1 : k < 1)
    {x : R3} (hx : x ∈ Submission.Lib.PolyhedralTorus.tube) :
    (framedRead (squareRound hk x)).1 = Complex.equivRealProdCLM (squareAngle (squareChart.symm x).1 : ℂ) := by
  exact congrArg (fun p : Circle × ℂ => Complex.equivRealProdCLM (p.1:ℂ))
    (polarChart.left_inv (squareRound_source hk hk1 hx).2)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
