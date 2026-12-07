-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/FlatDehnDisk.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.DehnDisk

/-! A finite singular disk on an ordinary planar square with a clean annular
collar. The inward horizontal normal keeps both the collar and its cap in the
source plane. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Metric Function LeanEval.KnotTheory
open Submission.Lib.PolyhedralTorus Submission.Lib.PolyhedralRegions
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary

def planeInclusion : Plane →ₗ[ℝ] R3 where
  toFun w := WithLp.toLp 2 ![w.1,w.2,0]
  map_add' a b := by apply PiLp.ext; intro i; fin_cases i <;> simp
  map_smul' t a := by apply PiLp.ext; intro i; fin_cases i <;> simp

theorem horizontal_planeInclusion (w : Plane) : horizontal (planeInclusion w) = w := rfl

theorem planeInclusion_horizontal {x : R3} (hx : x 2 = 0) : planeInclusion (horizontal x) = x := by
  apply PiLp.ext
  intro i
  fin_cases i
  · rfl
  · rfl
  · exact hx.symm

def flatSquare (r : ℝ) : Set R3 := {x | ‖horizontal x‖ ≤ r ∧ x 2 = 0}
def flatAnnulus (r R : ℝ) : Set R3 := flatSquare R ∩ {x | r ≤ ‖horizontal x‖}

theorem compact_flatSquare (r : ℝ) : IsCompact (flatSquare r) := by
  have eq : planeInclusion '' closedBall (0 : Plane) r = flatSquare r := by
    ext x
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨mem_closedBall_zero_iff.mp hw,rfl⟩
    · rintro ⟨hx,hz⟩
      exact ⟨horizontal x,mem_closedBall_zero_iff.mpr hx,planeInclusion_horizontal hz⟩
  exact eq ▸ (isCompact_closedBall (0:Plane) r).image planeInclusion.continuous_of_finiteDimensional

theorem compact_flatAnnulus (r R : ℝ) : IsCompact (flatAnnulus r R) :=
  (compact_flatSquare R).inter_right (isClosed_le continuous_const continuous_horizontal.norm)

theorem cuts_flatSquare (r : ℝ) : HasCutPlanes (flatSquare r) :=
  cuts_inter (cuts_horizontal_le r) (cuts_coord_eq 2 0)

theorem cuts_flatAnnulus (r R : ℝ) : HasCutPlanes (flatAnnulus r R) :=
  cuts_inter (cuts_flatSquare R) (cuts_horizontal_ge r)

private theorem flatAnnulus_depth {x : R3} (hx : x ∈ flatSquare 2) :
    depth x = 2 - ‖horizontal x‖ := by
  change max |‖horizontal x‖-2| |x 2| = _
  rw [hx.2,abs_zero,abs_of_nonpos (sub_nonpos.mpr hx.1),neg_sub,max_eq_left (sub_nonneg.mpr hx.1)]

theorem flat_core {x : R3} : x ∈ core ↔ ‖horizontal x‖ = 2 ∧ x 2 = 0 := by
  constructor
  · intro hx
    have h := (show depth x = 0 from hx).le
    have hz := (le_max_right |‖horizontal x‖-2| |x 2|).trans h
    exact ⟨(core_in_sides hx).1,abs_nonpos_iff.mp hz⟩
  · rintro ⟨hr,hz⟩
    change max |‖horizontal x‖ - 2| |x 2| = 0
    simp [hr,hz]

private def inward : Square := ⟨(-1,0),by norm_num [mem_sphere_zero_iff_norm,Prod.norm_def]⟩

private def readFlat : C(R3,Disk) := ⟨fun x => ballRetract (horizontal x),
  continuous_ballRetract.comp continuous_horizontal⟩

private def flatDiskModel : DiskCollarModel where
  side := flatAnnulus 1 2
  lid := flatSquare 1
  lower := flatAnnulus (3/2) 2
  normal := inward
  readLid := readFlat
  sideCompact := compact_flatAnnulus ..
  lidCompact := compact_flatSquare _
  lowerCompact := compact_flatAnnulus ..
  sideCuts := cuts_flatAnnulus ..
  lidCuts := cuts_flatSquare _
  sideTube := fun x hx => (flatAnnulus_depth hx.1).trans_le (by linarith [show 1 ≤ ‖horizontal x‖ from hx.2])
  coreSide := by
    intro x hx
    obtain ⟨hr,hz⟩ := flat_core.mp hx
    exact ⟨⟨hr.le,hz⟩,show 1 ≤ ‖horizontal x‖ by rw [hr]; norm_num⟩
  lowerSide := fun _ hx => ⟨hx.1,(by norm_num : (1:ℝ) ≤ 3/2).trans hx.2⟩
  lowerDepth := fun x hx => (flatAnnulus_depth hx.1).trans_lt (by linarith [show 3/2 ≤ ‖horizontal x‖ from hx.2])
  seam := by
    intro x hs ht
    let z : Square := ⟨horizontal x,mem_sphere_zero_iff_norm.mpr (le_antisymm ht.1 hs.2)⟩
    refine ⟨z,Subtype.ext (ballRetract_of_norm_le ht.1),?_⟩
    have hp : (rimPoint (z,inward)).val = point z (-1,0) := by
      change point z ((1 : ℝ) • ((-1,0) : Plane)) = _
      rw [one_smul]
    rw [hp,← planeInclusion_horizontal ht.2]
    apply PiLp.ext
    intro i
    fin_cases i
    · change (2 + -1) * x 0 = x 0
      ring
    · change (2 + -1) * x 1 = x 1
      ring
    · rfl

/-- An embedded topological disk with polygonal rim gives a finite
piecewise affine singular disk on the flat square of radius two. Its outer
annulus is embedded and the outer quarter has unique preimages everywhere. -/
theorem planar_polyhedral_disk_of_polygon {P : PLKnot} (hP : P.IsSimple)
    {U : Set R3} (hU : IsOpen U) (d : C(Disk,R3)) (hu : range d ⊆ U) (hd : Injective d)
    (hm : range (fun z : Square => d (includeSquare z)) = P.image) :
    ∃ f : C(R3,R3), AffineOnPolytopes f (flatSquare 2) ∧ MapsTo f (flatSquare 2) U ∧
      f '' core = P.image ∧ InjOn f (flatAnnulus 1 2) ∧
      ∀ x ∈ flatAnnulus (3/2) 2, ∀ y ∈ flatSquare 2, f x = f y → x = y := by
  have pin : P.image ⊆ U := by
    rw [← hm]
    rintro _ ⟨z,rfl⟩
    exact hu (mem_range_self _)
  obtain ⟨e,em,ha⟩ := Piccirillo__productTubeOfEdgeCircle.TubeModel.chart_of_polygon hP
    (hU.interior_eq.symm ▸ pin)
  have H := collared_polyhedral_disk_on flatDiskModel e ha hU (e.inside.trans interior_subset) d hu hd (hm.trans em.symm)
  have eq : flatDiskModel.side ∪ flatDiskModel.lid = flatSquare 2 := by
    ext x
    constructor
    · rintro (hs|ht)
      · exact hs.1
      · exact ⟨ht.1.trans (by norm_num),ht.2⟩
    · intro hx
      rcases le_total 1 ‖horizontal x‖ with hs|ht
      · exact Or.inl ⟨hx,hs⟩
      · exact Or.inr ⟨ht,hx.2⟩
  exact em ▸ eq ▸ H

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
