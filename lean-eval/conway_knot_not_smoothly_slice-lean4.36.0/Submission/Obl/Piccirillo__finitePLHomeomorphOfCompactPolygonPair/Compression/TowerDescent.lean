-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/TowerDescent.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.FramedLevelTower
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SmoothImageCircle

/-! Descent of essential disks through a finite compression tower and
recovery of the smooth rim in its original physical open set. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Metric Topology LeanEval.KnotTheory
open Submission.Lib.KnotTrace (IsZeroFraming)
open Submission.Lib.MeridianModels (Tube)
open Submission.Lib.KnotMotion (SmoothMotion)
open scoped ContDiff

namespace DoubleCoverStep
variable {X : Type} [TopologicalSpace X] {f : C(X,R3)} {L : LiftedDisk f} (S : DoubleCoverStep L)

theorem range_down : range S.down = S.neighborhood := by
  refine subset_antisymm (range_subset_iff.mpr fun x => (S.cover x).property) ?_
  intro y hy
  obtain ⟨e⟩ := S.twoSheets ⟨y,hy⟩
  exact ⟨(e 0).val,congrArg Subtype.val (show S.cover (e 0).val = ⟨y,hy⟩ from (e 0).property)⟩

/-- The projection into the previous stage is two-sheeted on its open image. -/
theorem covering_down : IsOpen (range S.down) ∧ IsCoveringMapOn S.down (range S.down) ∧
    ∀ y ∈ range S.down, Nat.card ↥(S.down ⁻¹' {y}) = 2 := by
  rw [S.range_down]
  refine ⟨S.openNeighborhood,IsCoveringMapOn.of_isCoveringMap_subtype S.openNeighborhood
    (fun x => (S.cover x).property) S.covering,?_⟩
  intro y hy
  obtain ⟨e⟩ := S.twoSheets ⟨y,hy⟩
  have eq : S.down ⁻¹' {y} = S.cover ⁻¹' {⟨y,hy⟩} := by
    ext z
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  rw [eq,← Nat.card_congr e,Nat.card_fin]

end DoubleCoverStep

namespace AffineLevelDisk
variable {ρ : R3 → ℝ} {O : Set R3} (A : AffineLevelDisk ρ O)

/-- A geometric property invariant under single double-cover descent goes
from the last stage to the first, with the physical projection at each step. -/
theorem descend (P : (Y : TopCat.{0}) → (Y → R3) → Prop)
    (one : ∀ (Y Z : TopCat.{0}) [T2Space Y] [T2Space Z] (q : Y → R3) (p : C(Z,Y)),
      IsLocalHomeomorph q → IsOpen (range p) → IsCoveringMapOn p (range p) →
      (∀ y ∈ range p, Nat.card ↥(p ⁻¹' {y}) = 2) → P Z (q ∘ p) → P Y q)
    {allowed : (L : LiftedDisk A.baseMap) → Set L.ambient → Prop} {L M : LiftedDisk A.baseMap}
    (chain : Relation.ReflTransGen (DiskTowerStep allowed) L M) :
    P M.ambient (A.physicalProjection M) → P L.ambient (A.physicalProjection L) := by
  have down (C : LiftedDisk A.baseMap) (S : DoubleCoverStep C) :
      P S.next.ambient (A.physicalProjection S.next) → P C.ambient (A.physicalProjection C) := by
    let := C.hausdorff
    let := S.hausdorff
    obtain ⟨op,cov,two⟩ := S.covering_down
    exact one C.ambient S.space _ S.down (A.physical_local C) op cov two
  induction chain with
  | refl => exact id
  | tail _ step ih =>
    obtain ⟨S,_,rfl⟩ := step
    exact fun h => ih (down _ S h)

theorem start_projection_injective (openO : IsOpen O) :
    Injective (A.physicalProjection (A.start openO)) := A.chart.symm.injective.comp Subtype.val_injective

theorem start_projection_range (openO : IsOpen O) :
    range (A.physicalProjection (A.start openO)) = O := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨p,hp,eq⟩ := y.property
    change A.chart.symm y.val ∈ O
    rwa [← eq,A.chart.symm_apply_apply]
  · intro hx
    exact ⟨⟨A.chart x,mem_image_of_mem A.chart hx⟩,A.chart.symm_apply_apply x⟩

end AffineLevelDisk

/-- Local physical equations of a smooth disk transverse to a prescribed level along its rim. -/
def NeatLevelCharts {Y : Type*} [TopologicalSpace Y] (q : Y → R3) (ρ : R3 → ℝ)
    (disk : C(RoundDisk,Y)) : Prop :=
  ∀ z : RoundDisk, ∃ (V : Set Y) (p : OpenPartialHomeomorph R3 (ℂ × ℝ)),
    IsOpen V ∧ disk z ∈ V ∧ InjOn q V ∧ q '' V = p.source ∧
    ContDiffOn ℝ ∞ p p.source ∧ ContDiffOn ℝ ∞ p.symm p.target ∧
    (‖z.val‖ < 1 → ∀ y ∈ V, y ∈ range disk ↔ (p (q y)).2 = 0) ∧
    (‖z.val‖ = 1 → ∀ y ∈ V, (y ∈ range disk ↔ (p (q y)).2 = 0 ∧ (p (q y)).1.re ≤ 0) ∧
      (ρ (q y) = 0 ↔ (p (q y)).1.re = 0))

/-- A physically charted embedded disk. At interior points the disk is a
plane; on the boundary its two defining inequalities use the ambient level
as the first real coordinate. -/
structure NeatCompressionDisk {Y : Type*} [TopologicalSpace Y] (q : Y → R3) (ρ : R3 → ℝ) where
  disk : C(RoundDisk,Y)
  injective : Injective disk
  contact : ∀ z, ρ (q (disk z)) = 0 ↔ ‖z.val‖ = 1
  essential : ¬∃ c : C(RoundDisk,{x | ρ x = 0}), ∀ z, ‖z.val‖ = 1 → (c z).val = q (disk z)
  chart : NeatLevelCharts q ρ disk

namespace NeatCompressionDisk
variable {Y : Type*} [TopologicalSpace Y] {q : Y → R3} {ρ : R3 → ℝ}

/-- Read the disk in physical space through an open embedding. All image
charts apply there without any loss of the local range equalities. -/
def map_openEmbedding (D : NeatCompressionDisk q ρ) (eq : IsOpenEmbedding q) :
    NeatCompressionDisk (id : R3 → R3) ρ where
  disk := (⟨q,eq.continuous⟩ : C(Y,R3)).comp D.disk
  injective := eq.injective.comp D.injective
  contact := D.contact
  essential := D.essential
  chart := by
    intro z
    obtain ⟨V,p,op,mem,_,source,sp,si,inside,rim⟩ := D.chart z
    have pull (x : Y) : q x ∈ range (q ∘ D.disk) ↔ x ∈ range D.disk := by
      constructor
      · rintro ⟨w,hw⟩
        exact ⟨w,eq.injective hw⟩
      · rintro ⟨w,rfl⟩
        exact mem_range_self w
    refine ⟨q '' V,p,eq.isOpenMap _ op,mem_image_of_mem q mem,injective_id.injOn,
      (image_id _).trans source,sp,si,?_,?_⟩
    · rintro hz _ ⟨x,hx,rfl⟩
      exact (pull x).trans (inside hz x hx)
    · rintro hz _ ⟨x,hx,rfl⟩
      exact ⟨(pull x).trans (rim hz x hx).1,(rim hz x hx).2⟩

theorem smooth_rim (D : NeatCompressionDisk q ρ) (qc : Continuous q) (qi : Injective q) :
    ∃ K : Knot, range K.curve = range (fun z : Circle => q (D.disk (roundRim z))) := by
  apply CurveLength.smooth_knot_of_neat_rim q qc qi D.disk D.injective ρ D.contact
  intro z hz
  obtain ⟨V,p,_,mem,_,src,sp,si,_,rim⟩ := D.chart z
  exact ⟨V,p,mem,src,sp,si,rim hz⟩

end NeatCompressionDisk

/-- A neat disk at the bottom of the tower gives both a physical neat
compression disk in the prescribed region and a smooth motion of its rim. -/
theorem FramedLevelCompression.recover_neat_in {J : Knot} {t : Tube} {U : Set R3} {δ : ℝ}
    (F : FramedLevelCompression t U δ) (ht : IsZeroFraming J t)
    (D : NeatCompressionDisk (F.disk.physicalProjection (F.disk.start F.openRegion)) F.level) :
    ∃ (d : NeatCompressionDisk (id : R3 → R3) F.level) (K : Knot), range d.disk ⊆ F.region ∧
      range (fun z : Circle => d.disk (roundRim z)) = range K.curve ∧
      SmoothMotionIn U (range K.curve) (range J.curve) := by
  let q := F.disk.physicalProjection (F.disk.start F.openRegion)
  have eq : IsOpenEmbedding q := F.disk.chart.symm.isOpenEmbedding.comp
    ((F.disk.chart.isOpenMap F.region F.openRegion).isOpenEmbedding_subtypeVal)
  let d := D.map_openEmbedding eq
  obtain ⟨K,rim⟩ := d.smooth_rim continuous_id injective_id
  have inside : range d.disk ⊆ F.region := by
    rintro _ ⟨z,rfl⟩
    exact (F.disk.start_projection_range F.openRegion) ▸ (mem_range_self (f := q) (D.disk z))
  refine ⟨d,K,inside,rim.symm,F.recover_in ht d.disk d.injective inside (fun z => ?_) d.essential rim.symm⟩
  exact (d.contact (roundRim z)).mpr (Circle.norm_coe z)

theorem FramedLevelCompression.recover_neat {J : Knot} {t : Tube} {U : Set R3} {δ : ℝ}
    (F : FramedLevelCompression t U δ) (ht : IsZeroFraming J t)
    (D : NeatCompressionDisk (F.disk.physicalProjection (F.disk.start F.openRegion)) F.level) :
    ∃ (d : NeatCompressionDisk (id : R3 → R3) F.level) (K : Knot), range d.disk ⊆ F.region ∧
      range (fun z : Circle => d.disk (roundRim z)) = range K.curve ∧
      SmoothMotion (range K.curve) (range J.curve) := by
  obtain ⟨d, K, within, rim, motion⟩ := F.recover_neat_in ht D
  exact ⟨d, K, within, rim, motion.smoothMotion⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
