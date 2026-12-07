import Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.CuffMotion.Cuffs
import Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation.Charts

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set hiding center
open Function LeanEval.KnotTheory
open Submission.Lib.KnotTrace Submission.Lib.PantsBlock
open Submission.Lib.MarkedHandles (redCircle tubeImage)
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.CuffMotion
open Submission.Obl.Piccirillo__linearizeBidiskDifference (radius_norm)
open scoped Topology ContDiff

noncomputable section

theorem cuff_coordinate_bounds (p : Plane) : |p.1| ≤ radius p ∧ |p.2| ≤ radius p := by
  rw [radius_norm]
  exact ⟨Complex.abs_re_le_norm _,Complex.abs_im_le_norm _⟩

/-- Horizontal strips of width one eighth around the three core circles. -/
def cuffRing (i : Fin 3) : Set Plane := {x | rimDistance i x ∈ Icc (baseRadius i - 1/8) (baseRadius i + 1/8)}

theorem cuff_point_ring (i : Fin 3) {u v : Plane} (hu : u ∈ circle1) (hv : radius v ≤ 2) :
    (collarPoint i u v).1 ∈ cuffRing i := by
  have bd := abs_le.mp ((cuff_coordinate_bounds v).1.trans hv)
  change rimDistance i _ ∈ Icc _ _
  rw [distance_collarPoint i hu ((cuff_coordinate_bounds v).1.trans hv)]
  fin_cases i <;> simp [cuffRadius,baseRadius,fiberSign] <;> constructor <;> linarith [bd.1,bd.2]

private theorem outer_distance (x : Plane) : rimDistance 2 x = radius x := by simp [rimDistance,center]

theorem cuff_point_block (i : Fin 3) {u v : Plane} (hu : u ∈ circle1) (hv : radius v ≤ 2) :
    collarPoint i u v ∈ block := by
  let x := (collarPoint i u v).1
  have bounds : rimDistance i x ∈ Icc (baseRadius i - 1/8) (baseRadius i + 1/8) := cuff_point_ring i hu hv
  obtain ⟨lo,hi⟩ := bounds
  obtain ⟨h₀,h₁,h₂⟩ := distance_bounds x
  have z : |v.2 / 16| ≤ 1 := by
    have b := (cuff_coordinate_bounds v).2.trans hv
    rw [abs_div]; norm_num; linarith
  change radius x ≤ 9/2 ∧ 1/2 ≤ rimDistance 0 x ∧ 1/2 ≤ rimDistance 1 x ∧ |v.2/16| ≤ 1
  fin_cases i <;> norm_num [baseRadius,outer_distance] at lo hi <;>
    exact ⟨by linarith,by linarith,by linarith,z⟩

private theorem cuff_rings_disjoint : Pairwise fun i j => Disjoint (cuffRing i) (cuffRing j) := by
  intro i j neq
  apply disjoint_left.mpr
  rintro x ⟨lo,hi⟩ ⟨lo',hi'⟩
  obtain ⟨h₀,h₁,h₂⟩ := distance_bounds x
  fin_cases i <;> fin_cases j <;> first
    | exact neq rfl
    | norm_num [baseRadius,outer_distance] at lo hi lo' hi'; linarith

theorem cuff_tubes_clear (P : Chart) (i : Fin 3) : Disjoint (tubeImage (P.tube i)) redCircle := by
  apply P.avoidsRed.mono_left
  rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
  exact mem_image_of_mem P.coord (cuff_point_block i hu (hv.trans (by norm_num)))

theorem cuff_tubes_disjoint (P : Chart) : Pairwise fun i j => Disjoint (tubeImage (P.tube i)) (tubeImage (P.tube j)) := by
  intro i j neq
  apply disjoint_left.mpr
  rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩ ⟨⟨w,z⟩,⟨hw,hz⟩,eq⟩
  have bv : radius v ≤ 2 := hv.trans (by norm_num)
  have bz : radius z ≤ 2 := hz.trans (by norm_num)
  have same := P.coord.injOn (P.definedOn (cuff_point_block j hw bz)) (P.definedOn (cuff_point_block i hu bv)) eq
  exact disjoint_left.mp (cuff_rings_disjoint neq) (cuff_point_ring i hu bv)
    ((congrArg Prod.fst same) ▸ cuff_point_ring j hw bz)

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
