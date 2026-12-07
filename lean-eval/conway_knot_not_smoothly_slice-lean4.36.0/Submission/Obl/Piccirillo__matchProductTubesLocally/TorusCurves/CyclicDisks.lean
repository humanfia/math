-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/CyclicDisks.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CyclicPlane
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.OrderedMeridians

/-! The lifts of an essential torus circle cut off a nested sequence of Jordan disks. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CyclicPlane

open Set Metric Function Topology Bornology Real Submission.Lib.SquareTubeGeometry

def dilate (i : ℤ) : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero (scale i) (scale_pos i).ne'

def shift (i : ℤ) (x : Punctured) : Punctured :=
  polar ((polar.symm x).1+i*(2*π),(polar.symm x).2)

theorem shift_value (i : ℤ) (x : Punctured) : (shift i x).val = dilate i x.val := by
  obtain ⟨p,rfl⟩ := polar.surjective x
  rw [shift,polar.symm_apply_apply]
  exact polar_shift p i

theorem quotient_shift (i : ℤ) (x : Punctured) : quotient (shift i x) = quotient x :=
  (quotient_eq_iff _ _).mpr ⟨i,shift_value i x⟩

theorem scale_injective : Injective scale := by
  intro i j h
  exact Int.cast_injective (α := ℝ) (mul_right_cancel₀ (by positivity : 2*π ≠ 0) (Real.exp_injective h))

/-- A lift of a parametrized torus circle and its filled planar Jordan disk. -/
structure LiftedDisk (f : C(Square,Torus)) where
  curve : C(Square,Punctured)
  projects : ∀ z, quotient (curve z) = f z
  chart : Plane ≃ₜ Plane
  rim : chart '' sphere 0 1 = range (fun z => (curve z).val)
  center : (0 : Plane) ∈ interior (chart '' closedBall 0 1)

private theorem center_of_essential (g : C(Square,Punctured)) (ess : ¬g.Nullhomotopic)
    (e : Plane ≃ₜ Plane) (he : e '' sphere 0 1 = range (fun z => (g z).val)) :
    (0 : Plane) ∈ interior (e '' closedBall 0 1) := by
  let B := e '' closedBall (0:Plane) 1
  have fr : frontier B = range (fun z => (g z).val) := by
    rw [show B = e '' closedBall 0 1 from rfl,←e.image_frontier,frontier_closedBall _ one_ne_zero,he]
  have noRim : (0 : Plane) ∉ frontier B := by
    rw [fr]
    rintro ⟨z,hz⟩
    exact (g z).property (mem_singleton_iff.mpr hz)
  by_contra bad
  have out : (0 : Plane) ∉ B := fun h => noRim ⟨subset_closure h,bad⟩
  let toP : C(B,Punctured) := ⟨fun z => ⟨z.val,fun h => out (mem_singleton_iff.mp h ▸ z.2)⟩,
    continuous_subtype_val.subtype_mk _⟩
  have cB : IsClosed B := ((isCompact_closedBall _ _).image e.continuous).isClosed
  let toB : C(Square,B) := ⟨fun z => ⟨(g z).val,cB.frontier_subset (fr.symm ▸ mem_range_self z)⟩,
    (continuous_subtype_val.comp g.continuous).subtype_mk _⟩
  let : ContractibleSpace (CellDisk Plane) := contractibleSpace_closedBall zero_le_one
  let : ContractibleSpace B := (e.image (closedBall 0 1)).contractibleSpace_iff.mp inferInstance
  exact ess (((id_nullhomotopic B).comp_left toB).comp_right toP)

theorem lifted_disk (f : C(Square,Torus)) (fi : Injective f)
    (fh : (ContinuousMap.fst.comp f).Nullhomotopic) (ess : ¬f.Nullhomotopic) :
    Nonempty (LiftedDisk f) := by
  obtain ⟨g,hg⟩ := lift f fh
  have hcomp : quotient.comp g = f := ContinuousMap.ext hg
  have gi : Injective (fun z => (g z).val) := fun _ _ h => fi
    ((hg _).symm.trans ((congrArg quotient (Subtype.ext h)).trans (hg _)))
  let G := (ContinuousMap.subtypeVal Punctured).comp g
  obtain ⟨e,he⟩ := planar_jordan G gi
  exact ⟨⟨g,hg,e,he,center_of_essential g (fun h => ess (hcomp ▸ h.comp_right quotient)) e he⟩⟩

namespace LiftedDisk

variable {f h : C(Square,Torus)}

def region (d : LiftedDisk f) (k : ℤ) := (d.chart.trans (dilate k)) '' closedBall (0:Plane) 1

theorem compact_region (d : LiftedDisk f) (i : ℤ) : IsCompact (d.region i) :=
  (isCompact_closedBall _ _).image (d.chart.trans (dilate i)).continuous

theorem center_region (d : LiftedDisk f) (i : ℤ) : (0 : Plane) ∈ interior (d.region i) := by
  change (0 : Plane) ∈ interior ((dilate i ∘ d.chart) '' closedBall 0 1)
  rw [image_comp,← (dilate i).image_interior]
  refine ⟨0,d.center,?_⟩
  change scale i • (0:Plane) = 0
  exact smul_zero _

theorem frontier_region (d : LiftedDisk f) (i : ℤ) : frontier (d.region i) =
    range (fun z => (shift i (d.curve z)).val) := by
  rw [region,← (d.chart.trans (dilate i)).image_frontier,frontier_closedBall _ one_ne_zero]
  change (dilate i ∘ d.chart) '' sphere 0 1 = _
  rw [image_comp,d.rim,←range_comp]
  exact congrArg range (funext fun z => (shift_value i (d.curve z)).symm)

theorem disjoint_periods (d : LiftedDisk f) (fi : Injective f) {i j : ℤ} (ne : i ≠ j) :
    Disjoint (frontier (d.region i)) (frontier (d.region j)) := by
  rw [d.frontier_region,d.frontier_region]
  apply disjoint_left.mpr
  rintro _ ⟨u,rfl⟩ ⟨v,hv⟩
  have he : shift j (d.curve v) = shift i (d.curve u) := Subtype.ext hv
  have uv : v = u := fi (by simpa only [quotient_shift,d.projects] using congrArg quotient he)
  subst v
  change (shift j (d.curve u)).val = (shift i (d.curve u)).val at hv
  rw [shift_value,shift_value] at hv
  have nz : (d.curve u).val ≠ 0 := fun eq => (d.curve u).property (mem_singleton_iff.mpr eq)
  exact ne (scale_injective ((smul_left_injective ℝ nz) hv.symm))

theorem disjoint_other (d : LiftedDisk f) (e : LiftedDisk h) (dis : Disjoint (range f) (range h)) (i j : ℤ) :
    Disjoint (frontier (d.region i)) (frontier (e.region j)) := by
  rw [d.frontier_region,e.frontier_region]
  apply disjoint_left.mpr
  rintro _ ⟨u,rfl⟩ ⟨v,hv⟩
  have he : shift j (e.curve v) = shift i (d.curve u) := Subtype.ext hv
  exact disjoint_left.mp dis (mem_range_self u) ⟨v,by
    simpa only [quotient_shift,e.projects,d.projects] using congrArg quotient he⟩

end LiftedDisk

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CyclicPlane
