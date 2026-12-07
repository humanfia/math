-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/LevelTower.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.PolyhedralLevel
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.PolyhedralLevelDisk
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CompressionDisk

/-! A finite disk tower attached to a singular compression of a regular
level. Every lifted rim still has its original essentiality obstruction in
physical coordinates. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Metric Geometry LeanEval.KnotTheory
open Submission.Lib.PolyhedralTorus Submission.Lib.PolyhedralRegions Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary
open scoped ContDiff

private theorem one_side_of_disk (ρ : R3 → ℝ) (hc : Continuous ρ) (d : C(Disk,R3))
    (contact : ∀ w, ρ (d w) = 0 ↔ ‖w.val‖ = 1) :
    (∀ w, ρ (d w) ≤ 0) ∨ (∀ w, 0 ≤ ρ (d w)) := by
  let U := ball (0:Plane) 1
  let j : C(U,Disk) := ⟨fun p => ⟨p.val,ball_subset_closedBall p.property⟩, continuous_subtype_val.subtype_mk _⟩
  let k (p : U) := ρ (d (j p))
  have ck : Continuous k := hc.comp (d.continuous.comp j.continuous)
  have nz (p : U) : k p ≠ 0 := fun h =>
    (mem_ball_zero_iff.mp p.property).ne ((contact (j p)).mp h)
  let := isPreconnected_iff_preconnectedSpace.mp ((convex_ball (0:Plane) 1).isPreconnected)
  rcases isPreconnected_univ.mapsTo_Ioi_or_Iio ck.continuousOn (fun p _ => nz p) with pos | neg
  · right
    intro w
    rcases (mem_closedBall_zero_iff.mp w.property).lt_or_eq with hw | hw
    · exact (pos (x := ⟨w.val,mem_ball_zero_iff.mpr hw⟩) trivial).le
    · exact ((contact w).mpr hw).ge
  · left
    intro w
    rcases (mem_closedBall_zero_iff.mp w.property).lt_or_eq with hw | hw
    · exact (neg (x := ⟨w.val,mem_ball_zero_iff.mpr hw⟩) trivial).le
    · exact ((contact w).mpr hw).le

/-- Polyhedral coordinates and a triangulated singular square disk with a
level-essential rim. The coordinate inverse is regular on a finite physical
tetrahedral cover and fixes the exterior of that tetrahedron. -/
structure AffineLevelDisk (ρ : R3 → ℝ) (O : Set R3) where
  chart : R3 ≃ₜ R3
  enclosing : AffineBasis (Fin 4) ℝ R3
  coordinatesRegular : Submission.Lib.SmoothTetrahedra.RegularCoverOn chart.symm (solid enclosing)
  coordinatesFixed : EqOn chart.symm id (interior (solid enclosing))ᶜ
  mesh : SimplicialComplex ℝ R3
  finiteMesh : mesh.faces.Finite
  space : mesh.space = flatSquare 2
  map : C(R3,R3)
  affine : ∀ s ∈ mesh.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn map A (convexHull ℝ (s : Set R3))
  inOpen : MapsTo map (flatSquare 2) (chart '' O)
  sign : ℝ
  sign_unit : sign = 1 ∨ sign = -1
  levelCuts : HasCutPlanes (chart '' {x | ρ x = 0})
  sideCuts : HasCutPlanes (chart '' {x | sign * ρ x ≤ 0})
  inSide : MapsTo map (flatSquare 2) (chart '' {x | sign * ρ x ≤ 0})
  onLevel : ∀ z : Square, ρ (chart.symm (map (flatDiskChart (includeSquare z)).val)) = 0
  essential : ¬∃ c : C(Disk,{x | ρ x = 0}), ∀ z,
    (c (includeSquare z)).val = chart.symm (map (flatDiskChart (includeSquare z)).val)

theorem affineLevelDisk_exists (ρ : R3 → ℝ) (smooth : ContDiff ℝ ∞ ρ)
    (compact : IsCompact {x | ρ x = 0}) (reg : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0)
    {O : Set R3} (openO : IsOpen O) (d : C(Disk,R3)) (inO : range d ⊆ O)
    (contact : ∀ w, ρ (d w) = 0 ↔ ‖w.val‖ = 1)
    (ess : ¬∃ c : C(Disk,{x | ρ x = 0}), ∀ z, (c (includeSquare z)).val = d (includeSquare z)) :
    Nonempty (AffineLevelDisk ρ O) := by
  obtain ⟨e,b,c0,cn,cp,off,regular,_⟩ := polyhedral_regular_level_coordinates ρ smooth compact reg
  have choose : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ HasCutPlanes (e '' {x | σ * ρ x ≤ 0}) ∧
      range d ⊆ {x | σ * ρ x ≤ 0} := by
    rcases one_side_of_disk ρ smooth.continuous d contact with hn | hp
    · exact ⟨1,Or.inl rfl,by simpa using cn,by simpa [range_subset_iff] using hn⟩
    · exact ⟨-1,Or.inr rfl,by simpa using cp,by simpa [range_subset_iff] using hp⟩
  obtain ⟨σ,unit,sideCuts,side⟩ := choose
  obtain ⟨K,g,fin,sp,aff,openMap,inSide,rim,essential⟩ := affine_disk_in_level_side e
    {x | ρ x = 0} {x | σ * ρ x ≤ 0} c0 sideCuts openO d inO side
    (fun z => (contact _).mpr (mem_sphere_zero_iff_norm.mp z.property)) ess
  exact ⟨⟨e,b,regular,off,K,fin,sp,g,aff,openMap,σ,unit,c0,sideCuts,inSide,rim,essential⟩⟩

namespace AffineLevelDisk
variable {ρ : R3 → ℝ} {O : Set R3} (A : AffineLevelDisk ρ O)

abbrev baseMap := A.map.restrict A.mesh.space

def parameter : Disk ≃ₜ A.mesh.space := flatDiskChart.trans (Homeomorph.setCongr A.space.symm)

def physicalProjection (L : LiftedDisk A.baseMap) : C(L.ambient,R3) :=
  (⟨A.chart.symm,A.chart.symm.continuous⟩ : C(R3,R3)).comp L.projection

theorem physical_local (L : LiftedDisk A.baseMap) : IsLocalHomeomorph (A.physicalProjection L) :=
  A.chart.symm.isOpenEmbedding.isLocalHomeomorph.comp L.localProjection

def lifted (L : LiftedDisk A.baseMap) : C(Disk,L.ambient) :=
  L.disk.comp ⟨A.parameter,A.parameter.continuous⟩

theorem projects (L : LiftedDisk A.baseMap) (w : Disk) :
    A.physicalProjection L (A.lifted L w) = A.chart.symm (A.map (flatDiskChart w).val) :=
  congrArg A.chart.symm (L.projects (A.parameter w))

theorem lifted_data (L : LiftedDisk A.baseMap) :
    (∀ w, A.sign * ρ (A.physicalProjection L (A.lifted L w)) ≤ 0) ∧
      (∀ z, ρ (A.physicalProjection L (A.lifted L (includeSquare z))) = 0) ∧
      ¬∃ c : C(Disk,{x | ρ x = 0}), ∀ z,
        (c (includeSquare z)).val = A.physicalProjection L (A.lifted L (includeSquare z)) := by
  simp only [projects]
  refine ⟨fun w => ?_, A.onLevel, A.essential⟩
  obtain ⟨x,hx,eq⟩ := A.inSide (flatDiskChart w).property
  rwa [← eq,A.chart.symm_apply_apply]

theorem starts_in_region :
    range A.baseMap ⊆ A.chart '' O := range_subset_iff.mpr fun x => A.inOpen (A.space ▸ x.property)

def start (openO : IsOpen O) : LiftedDisk A.baseMap :=
  LiftedDisk.inOpen (A.chart.isOpenMap O openO) A.starts_in_region

theorem terminal (openO : IsOpen O)
    (allowed : (L : LiftedDisk A.baseMap) → Set L.ambient → Prop) :
    ∃ L : LiftedDisk A.baseMap, Relation.ReflTransGen (DiskTowerStep allowed) (A.start openO) L ∧
      ∀ (N : Set L.ambient) (inN : range L.disk ⊆ N), IsOpen N → allowed L N →
        ∀ r : C(N,range L.disk), ((ContinuousMap.inclusion inN).comp r).Homotopic (.id N) →
        ∀ (E : TopCat.{0}) [T2Space E] [ConnectedSpace E] (p : C(E,N)), IsCoveringMap p →
          ¬ ∀ b : N, Nonempty (Fin 2 ≃ ↥(p ⁻¹' {b})) :=
  flat_square_tower_of_rigid A.finiteMesh A.space A.map (rigidCoverOfAffine A.mesh A.map A.affine)
    (A.chart.isOpenMap O openO) A.starts_in_region allowed

end AffineLevelDisk
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
