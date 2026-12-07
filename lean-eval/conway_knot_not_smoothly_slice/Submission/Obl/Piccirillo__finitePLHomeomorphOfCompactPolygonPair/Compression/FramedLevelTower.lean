-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/FramedLevelTower.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.LevelTower
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.RecoveredKnot

/-! Finite compression towers in the annular window of a framed knot. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Metric Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary
open Submission.Lib.KnotTrace (IsZeroFraming)
open Submission.Lib.MeridianModels (Tube)
open Submission.Lib.KnotMotion (SmoothMotion)
open Submission.Lib.RoundTubeGeometry (squareAngle)
open scoped ContDiff

/-- A finite affine compression disk and the physical longitude coordinates
needed to identify the rim of a disk returned down its covering tower. -/
structure FramedLevelCompression (t : Tube) (U : Set R3) (δ : ℝ) where
  level : R3 → ℝ
  smooth : ContDiff ℝ ∞ level
  compact : IsCompact {x | level x = 0}
  regular : ∀ x, level x = 0 → fderiv ℝ level x ≠ 0
  levelWithin : {x | level x = 0} ⊆ U
  region : Set R3
  openRegion : IsOpen region
  regionWithin : region ⊆ U
  radius : ℝ
  positive : 0 < radius
  small : radius < 1
  solidWithin : framedSolid t radius ⊆ U
  levelShell : {x | level x = 0} = framedLevel t radius
  band : C(Circle × Ioo (-δ) δ,R3)
  embedded : IsEmbedding band
  window : region ∩ {x | level x = 0} = range band
  longitude : ∀ p : Circle × Ioo (-δ) δ, ∃ w : ℂ, ‖w‖ = radius ∧
    band p = framedEval t ((p.1:ℂ),w)
  disk : AffineLevelDisk level region

theorem framedLevelCompression_of_spanning_disk {J : Knot} {t : Tube} (ht : IsZeroFraming J t)
    {U : Set R3} (openU : IsOpen U) (d : C(Disk,R3)) (hd : Injective d) (hu : range d ⊆ U)
    (hm : range (fun z : Square => d (includeSquare z)) = range J.curve)
    {δ : ℝ} (hδ : 0 < δ) (hπ : δ ≤ Real.pi) : Nonempty (FramedLevelCompression t U δ) := by
  obtain ⟨r,inside⟩ := (isCompact_range d.continuous).isBounded.subset_ball (0 : R3)
  obtain ⟨a,ha,h1,solid,ρ,O,g,B,shell,smooth,reg,Ssub,op,sub,gr,emb,win,coords,_,contact,ess⟩ :=
    regular_compression_in_solid ht (openU.inter isOpen_ball) d hd (subset_inter hu inside) hm hδ hπ
  have compact : IsCompact {x | ρ x = 0} :=
    (isCompact_closedBall (0 : R3) r).of_isClosed_subset (isClosed_eq smooth.continuous continuous_const)
      (Ssub.trans (inter_subset_right.trans ball_subset_closedBall))
  obtain ⟨disk⟩ := affineLevelDisk_exists ρ smooth compact reg op g gr contact ess
  let p := squareAngle.symm.prodCongr (Homeomorph.refl (Ioo (-δ) δ))
  let A := B.comp (⟨p,p.continuous⟩ : C(Circle × Ioo (-δ) δ,Square × Ioo (-δ) δ))
  have cover : range A = range B := p.surjective.range_comp B
  refine ⟨⟨ρ,smooth,compact,reg,Ssub.trans inter_subset_left,O,op,sub.trans inter_subset_left,
    a,ha,h1,solid.trans inter_subset_left,shell,A,emb.comp p.isEmbedding,win.trans cover.symm,?_,disk⟩⟩
  intro z
  obtain ⟨w,nw,eq⟩ := coords (p z)
  exact ⟨w,nw,eq.trans (congrArg (fun u : Circle => framedEval t ((u:ℂ),w))
    (squareAngle.apply_symm_apply z.1))⟩

namespace FramedLevelCompression

variable {J K : Knot} {t : Tube} {U : Set R3} {δ : ℝ} (F : FramedLevelCompression t U δ)

theorem recover_in (ht : IsZeroFraming J t) (d : C(RoundDisk,R3)) (hd : Injective d)
    (inside : range d ⊆ F.region) (rim : ∀ z, F.level (d (roundRim z)) = 0)
    (essential : ¬∃ c : C(RoundDisk,{x | F.level x = 0}), ∀ w, ‖w.val‖ = 1 → (c w).val = d w)
    (same : range (fun z : Circle => d (roundRim z)) = range K.curve) :
    SmoothMotionIn U (range K.curve) (range J.curve) :=
  (motion_in_solid_of_recovered_rim ht F.positive (F.small.trans (by norm_num)) F.band F.embedded
    F.window F.longitude d hd inside rim essential same).mono F.solidWithin

theorem recover (ht : IsZeroFraming J t) (d : C(RoundDisk,R3)) (hd : Injective d)
    (inside : range d ⊆ F.region) (rim : ∀ z, F.level (d (roundRim z)) = 0)
    (essential : ¬∃ c : C(RoundDisk,{x | F.level x = 0}), ∀ w, ‖w.val‖ = 1 → (c w).val = d w)
    (same : range (fun z : Circle => d (roundRim z)) = range K.curve) :
    SmoothMotion (range K.curve) (range J.curve) :=
  (F.recover_in ht d hd inside rim essential same).smoothMotion

end FramedLevelCompression
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
