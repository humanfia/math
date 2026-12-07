-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/LongitudeWindow.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.PeripheralDisk

/-! A singular longitudinal compression in the exterior, with its boundary
confined to a prescribed open window on a concentric torus. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Metric Function Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralTorus
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary

variable {D : Set R3} (e : Chart D)

/-- Product coordinates at every normal radius in the given chart. -/
def tubeRadial : C(unitInterval × Rim,e.carrier) :=
  ((chartCoordinates e).symm : C(Square × Disk,e.carrier)).comp ⟨radial,continuous_radial⟩

def tubeShell (r : unitInterval) : C(Rim,R3) :=
  ⟨fun a => (tubeRadial e (r,a)).val,
    continuous_subtype_val.comp ((tubeRadial e).continuous.comp (continuous_const.prodMk continuous_id))⟩

theorem tubeRadial_coordinates (p : unitInterval × Rim) :
    chartCoordinates e (tubeRadial e p) = radial p := (chartCoordinates e).apply_symm_apply _

theorem tubeShell_mem_carrier (r : unitInterval) (a : Rim) :
    tubeShell e r a ∈ e.carrier := (tubeRadial e (r,a)).property

theorem tubeShell_injective {r : unitInterval} (hr : 0 < r) : Injective (tubeShell e r) := by
  intro a b h
  have q := congrArg (chartCoordinates e) (show tubeRadial e (r,a) = tubeRadial e (r,b)
    from Subtype.ext h)
  rw [tubeRadial_coordinates,tubeRadial_coordinates] at q
  exact Prod.ext (congrArg (fun p : Square × Disk => p.1) q) (Subtype.ext (smul_right_injective _
    (unitInterval.coe_ne_zero.mpr hr.ne') (congrArg (fun p : Square × Disk => p.2.val) q)))

theorem tubeShell_radius {r s : unitInterval} {a b : Rim} (h : tubeShell e r a = tubeShell e s b) :
    r = s := by
  have q := congrArg (chartCoordinates e) (show tubeRadial e (r,a) = tubeRadial e (s,b) from Subtype.ext h)
  rw [tubeRadial_coordinates,tubeRadial_coordinates] at q
  exact Subtype.ext ((norm_radial (r,a)).symm.trans ((congrArg (fun p : Square × Disk => ‖p.2.val‖) q).trans
    (norm_radial (s,b))))

theorem tubeShell_inside {r : unitInterval} (hr : r < 1) (a : Rim) : tubeShell e r a ∈ interior e.carrier := by
  have him : e.coord.IsImage tube e.carrier :=
    fun {_} hx => e.coord.injOn.mem_image_iff e.definedOn hx
  let x := coordinates.symm (radial (r,a))
  have h : x.val ∈ interior tube := by
    by_contra h
    have fr : x.val ∈ frontier tube := ⟨subset_closure x.property,h⟩
    rw [frontier_tube] at fr
    have eq : (r : ℝ) = 1 := (norm_radial (r,a)).symm.trans
      ((congrArg (fun p : Square × Disk => ‖p.2.val‖) (coordinates.apply_symm_apply (radial (r,a))).symm).trans
        ((coordinates_depth x).trans fr))
    exact hr.ne (Subtype.ext eq)
  exact (him.interior (e.definedOn x.property)).mpr h

/-- The identity on the boundary of the square has no extension across the square. -/
theorem square_boundary_no_retraction (g : C(Disk,Square)) :
    ¬ ∀ z, g (includeSquare z) = z := by
  intro sec
  let q := (AddCircle.homeomorphCircle (by norm_num : (1:ℝ) ≠ 0)).symm.trans
    Submission.Lib.SolidTorusSlopes.squareParam
  let h := (q.symm : C(Square,Circle)).comp g
  let o : Disk := ⟨0,by simp⟩
  let := (convex_closedBall (0:Plane) 1).contractibleSpace ⟨o.val,o.property⟩
  let := (convex_closedBall (0:Plane) 1).locallyPathConnectedSpace
  obtain ⟨v,hv⟩ := Circle.exp_surjective (h o)
  obtain ⟨l,hl,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts h o v hv
  let i : C(Circle,Disk) := ⟨fun z => includeSquare (q z),
    (continuous_subtype_val.comp q.continuous).subtype_mk _⟩
  have eq := zpow_log_eq_zero 1 (l.comp i) (fun z => by
    change Circle.exp (l (includeSquare (q z))) = _
    apply (congrFun hl.2 (includeSquare (q z))).trans
    change q.symm (g (includeSquare (q z))) = _
    rw [sec,q.symm_apply_apply,zpow_one])
  norm_num at eq

/-- A longitudinal graph cannot bound even a singular disk inside this solid
torus, hence in particular cannot bound one on the torus level. -/
theorem tube_graph_essential (r : unitInterval) (μ : C(Square,Square)) :
    ¬ ∃ c : C(Disk,e.carrier), ∀ z, (c (includeSquare z)).val = tubeShell e r (z,μ z) := by
  rintro ⟨c,hc⟩
  let proj := ContinuousMap.fst.comp (((chartCoordinates e) : C(e.carrier,Square × Disk)).comp c)
  apply square_boundary_no_retraction proj
  intro z
  have he : c (includeSquare z) = tubeRadial e (r,z,μ z) := Subtype.ext (hc z)
  change (chartCoordinates e (c (includeSquare z))).1 = z
  rw [he,tubeRadial_coordinates]
  rfl

private def inwardRadius (r t : unitInterval) : unitInterval :=
  ⟨1 - (1-(r:ℝ)) * (t:ℝ), by
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr r.property.2) (sub_nonneg.mpr t.property.2),r.property.1]
    · linarith [mul_nonneg (sub_nonneg.mpr r.property.2) t.property.1]⟩

private theorem inwardRadius_end {r t : unitInterval} (hr : r < 1) :
    inwardRadius r t = r ↔ t = 1 := by
  constructor
  · intro h
    have he : 1 - (1-(r:ℝ)) * (t:ℝ) = (r:ℝ) := congrArg Subtype.val h
    apply Subtype.ext
    by_contra hn
    have ht : (t:ℝ) < 1 := lt_of_le_of_ne t.property.2 hn
    nlinarith [mul_pos (sub_pos.mpr (show (r:ℝ) < 1 from hr)) (sub_pos.mpr ht)]
  · rintro rfl
    exact Subtype.ext (by change 1 - (1-(r:ℝ)) * 1 = _; ring)

/-- The original spanning disk gives an essential singular disk whose only
contact with the selected torus is its prescribed simple longitudinal rim. -/
theorem proper_longitude_disk {U : Set R3} (he : e.carrier ⊆ U) (d : C(Disk,R3))
    (hu : range d ⊆ U) (hd : Injective d)
    (hm : range (fun z : Square => d (includeSquare z)) = e.mark)
    (r : unitInterval) (hr : r < 1) :
    ∃ (μ : C(Square,Square)) (f : C(Disk,R3)), range f ⊆ U ∧
      (∀ z, f (includeSquare z) = tubeShell e r (z,μ z)) ∧
      ∀ w, f w ∈ range (tubeShell e r) ↔ ‖w.val‖ = 1 := by
  obtain ⟨μ,y,⟨H⟩⟩ := compressing_longitude e d he hu hd hm
  let gamma (t : unitInterval) := (tubeShell e t).comp ((ContinuousMap.id Square).prodMk μ)
  let A : (ContinuousMap.const Square y.val).Homotopy (gamma 1) := {
    toContinuousMap := ⟨fun p => (H.symm p).val,continuous_subtype_val.comp H.symm.continuous⟩
    map_zero_left z := congrArg Subtype.val (H.symm.apply_zero z)
    map_one_left z := congrArg Subtype.val (H.symm.apply_one z) }
  let B : (gamma 1).Homotopy (gamma r) := {
    toFun p := (tubeRadial e (inwardRadius r p.1,p.2,μ p.2)).val
    continuous_toFun := by
      apply continuous_subtype_val.comp
      apply (tubeRadial e).continuous.comp
      refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (continuous_snd.prodMk (μ.continuous.comp continuous_snd))
      fun_prop
    map_zero_left z := by
      change tubeShell e (inwardRadius r 0) _ = tubeShell e 1 _
      rw [show inwardRadius r 0 = 1 from Subtype.ext (by change 1-(1-(r:ℝ))*0 = 1; ring)]
      rfl
    map_one_left z := by
      change tubeShell e (inwardRadius r 1) _ = tubeShell e r _
      rw [(inwardRadius_end hr).mpr rfl]
      rfl }
  let C := A.trans B
  obtain ⟨f,hf⟩ := disk_of_cone C.toContinuousMap (fun a b => (C.apply_zero a).trans (C.apply_zero b).symm)
  have rim (z : Square) : f (includeSquare z) = gamma r z :=
    (congrArg f (radialDisk_one z).symm).trans ((hf (1,z)).trans (C.apply_one z))
  refine ⟨μ,f,?_,rim,?_⟩
  · rintro _ ⟨w,rfl⟩
    obtain ⟨⟨t,z⟩,rfl⟩ := radialDisk_surjective w
    rw [hf]
    change A.trans B (t,z) ∈ U
    rw [ContinuousMap.Homotopy.trans_apply]
    split
    · exact (H.symm _).property.1
    · exact he (tubeRadial e _).property
  · intro w
    obtain ⟨⟨t,z⟩,rfl⟩ := radialDisk_surjective w
    rw [radialDisk_norm]
    constructor
    · rintro ⟨a,ha⟩
      rw [hf] at ha
      change tubeShell e r a = A.trans B (t,z) at ha
      rw [ContinuousMap.Homotopy.trans_apply] at ha
      split at ha
      · exact False.elim ((H.symm _).property.2 (ha ▸ tubeShell_inside e hr a))
      · have eq := tubeShell_radius e ha.symm
        have endTime := congrArg Subtype.val ((inwardRadius_end hr).mp eq)
        change 2 * (t:ℝ) - 1 = 1 at endTime
        linarith
    · intro ht
      obtain rfl : t = 1 := Subtype.ext ht
      rw [radialDisk_one,rim]
      exact mem_range_self (z,μ z)

/-- Removing the closed part of the level outside a chosen window leaves an
open ambient domain containing the entire singular disk. -/
theorem confine_level_to_window {X Y : Type*} [TopologicalSpace Y] {f : X → Y}
    {U S V : Set Y} (u : IsOpen U) (s : IsClosed S) (v : IsOpen V)
    (hu : range f ⊆ U) (hw : range f ∩ S ⊆ V) :
    ∃ O : Set Y, IsOpen O ∧ range f ⊆ O ∧ O ⊆ U ∧ O ∩ S ⊆ V := by
  refine ⟨U \ (S \ V),u.sdiff (s.sdiff v),?_,sdiff_subset,?_⟩
  · intro x hx
    exact ⟨hu hx,fun h => h.2 (hw ⟨hx,h.1⟩)⟩
  · rintro x ⟨⟨_,hn⟩,hs⟩
    exact not_not.mp (fun h => hn ⟨hs,h⟩)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
