-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/PeripheralDisk.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.TubeExterior

/-! A topological spanning disk supplies a compressible longitude on the
boundary of any product tube about its polygonal rim. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Metric Function Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralTorus Submission.Lib.TorusChartGluing
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary

def radialDisk : C(unitInterval × Square, Disk) where
  toFun p := (radial (p.1,p.2,p.2)).2
  continuous_toFun := (continuous_radial.comp (continuous_fst.prodMk
    (continuous_snd.prodMk continuous_snd))).snd

theorem radialDisk_one (z : Square) : radialDisk (1,z) = includeSquare z :=
  Subtype.ext (one_smul ℝ z.val)

theorem radialDisk_zero (z : Square) : (radialDisk (0,z)).val = 0 := zero_smul ℝ z.val

theorem radialDisk_norm (t : unitInterval) (z : Square) :
    ‖(radialDisk (t,z)).val‖ = (t : ℝ) := norm_radial (t,z,z)

theorem radialDisk_surjective : Surjective radialDisk := by
  intro w
  let dir : Square := ⟨(0,1),by norm_num [mem_sphere_zero_iff_norm,Prod.norm_def]⟩
  obtain ⟨⟨t,a,b⟩,ht⟩ := radial_surjective (dir,w)
  exact ⟨(t,b),congrArg (fun p : Square × Disk => p.2) ht⟩

/-- A cylinder map constant on its zero end descends through radial square
coordinates, retaining its values on every intermediate circle. -/
theorem disk_of_cone {Y : Type*} [TopologicalSpace Y]
    (H : C(unitInterval × Square,Y)) (center : ∀ a b, H (0,a) = H (0,b)) :
    ∃ g : C(Disk,Y), ∀ p, g (radialDisk p) = H p := by
  have onto := radialDisk_surjective
  have fibers (u v : unitInterval × Square) (he : radialDisk u = radialDisk v) : H u = H v := by
    rcases u with ⟨s,a⟩
    rcases v with ⟨t,b⟩
    have eq : s = t := Subtype.ext ((radialDisk_norm s a).symm.trans
      ((congrArg (fun w : Disk => ‖w.val‖) he).trans (radialDisk_norm t b)))
    subst t
    by_cases hs : s = 0
    · subst s
      exact center a b
    · have hn : (s : ℝ) ≠ 0 := unitInterval.coe_ne_zero.mpr hs
      have hxy : (s : ℝ) • a.val = (s : ℝ) • b.val := congrArg (fun w : Disk => w.val) he
      obtain rfl : a = b := Subtype.ext ((smul_right_injective _ hn) hxy)
      rfl
  let g (w : Disk) := H ((onto w).choose)
  have hg (p : unitInterval × Square) : g (radialDisk p) = H p :=
    fibers _ _ (onto (radialDisk p)).choose_spec
  have quotient := radialDisk.continuous.isClosedMap.isQuotientMap radialDisk.continuous onto
  have hgc : Continuous g := quotient.continuous_iff.mpr (H.continuous.congr (fun p => (hg p).symm))
  exact ⟨⟨g,hgc⟩,hg⟩

/-- A nullhomotopy on the square boundary gives a filling on the closed square
by collapsing the zero end of its radial parametrization. -/
theorem disk_extension_of_contraction {Y : Type*} [TopologicalSpace Y]
    (f : C(Square,Y)) (y : Y) (hf : f.Homotopic (.const _ y)) :
    ∃ g : C(Disk,Y), ∀ z, g (includeSquare z) = f z := by
  obtain ⟨H⟩ := hf.symm
  obtain ⟨g,hg⟩ := disk_of_cone H.toContinuousMap
    (fun a b => (H.apply_zero a).trans (H.apply_zero b).symm)
  exact ⟨g,fun z => (congrArg g (radialDisk_one z).symm).trans ((hg (1,z)).trans (H.apply_one z))⟩

variable {D : Set R3} (e : Chart D) (d : C(Disk,R3))

private abbrev diskRim := fun z : Square => d (includeSquare z)

private theorem diskRimMark (hm : range (diskRim d) = e.mark) (z : Square) :
    d (includeSquare z) ∈ e.mark := hm ▸ mem_range_self z

private def collarLongitude (hm : range (diskRim d) = e.mark) : C(Square,Square) := by
  let i : C(Square,e.carrier) :=
    ⟨fun z => ⟨d (includeSquare z), interior_subset (chart_mark_interior e (diskRimMark e d hm z))⟩,
      (d.continuous.comp (continuous_subtype_val.subtype_mk (fun z : Square =>
        sphere_subset_closedBall z.property))).subtype_mk _⟩
  exact ContinuousMap.fst.comp ((chartCoordinates e : C(e.carrier, Square × Disk)).comp i)

private theorem collarLongitude_bijective (hd : Injective d) (hm : range (diskRim d) = e.mark) :
    Bijective (collarLongitude e d hm) := by
  let c (z : Square) : e.carrier :=
    ⟨d (includeSquare z),interior_subset (chart_mark_interior e (diskRimMark e d hm z))⟩
  have zero (z : Square) : (chartCoordinates e (c z)).2.val = 0 :=
    (chart_fiber_zero_iff e (c z)).mpr (diskRimMark e d hm z)
  constructor
  · intro a b hab
    have he : chartCoordinates e (c a) = chartCoordinates e (c b) :=
      Prod.ext hab (Subtype.ext ((zero a).trans (zero b).symm))
    have hr : d (includeSquare a) = d (includeSquare b) :=
      congrArg (fun w : e.carrier => w.val) ((chartCoordinates e).injective he)
    exact Subtype.ext (congrArg (fun w : Disk => w.val) (hd hr))
  · intro a
    let z0 : Disk := ⟨0, by simp⟩
    let x := (chartCoordinates e).symm (a,z0)
    have hx : chartCoordinates e x = (a,z0) := (chartCoordinates e).apply_symm_apply _
    have hx0 := (chart_fiber_zero_iff e x).mp (congrArg (fun p : Square × Disk => p.2.val) hx)
    obtain ⟨z,hz⟩ : x.val ∈ range (diskRim d) := hm.symm ▸ hx0
    have he : c z = x := Subtype.ext hz
    exact ⟨z,congrArg (fun p : Square × Disk => p.1) ((congrArg (chartCoordinates e) he).trans hx)⟩

private theorem uniform_rim_collar (hm : range (diskRim d) = e.mark) :
    ∃ a : unitInterval, a < 1 ∧
      ∀ t : unitInterval, a ≤ t → ∀ z : Square, d (radialDisk (t,z)) ∈ e.carrier := by
  let f := d.comp radialDisk
  have atOne : ({1} : Set unitInterval) ×ˢ (univ : Set Square) ⊆ f ⁻¹' interior e.carrier := by
    rintro ⟨t,z⟩ ⟨ht,_⟩
    rcases eq_of_mem_singleton ht with rfl
    change d (radialDisk (1,z)) ∈ interior e.carrier
    rw [radialDisk_one]
    exact chart_mark_interior e (diskRimMark e d hm z)
  obtain ⟨V,W,hV,_,h1,hW,hsub⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (isOpen_interior.preimage f.continuous) atOne
  obtain ⟨b,hb,hbV⟩ := exists_Ioc_subset_of_mem_nhds (hV.mem_nhds (h1 (mem_singleton 1)))
    ⟨0,zero_lt_one⟩
  obtain ⟨a,hba,ha⟩ := exists_between hb
  exact ⟨a,ha,fun t ht z => interior_subset (hsub ⟨hbV ⟨hba.trans_le ht,le_top⟩,hW (mem_univ z)⟩)⟩

private theorem inside_avoids_mark (hd : Injective d) (hm : range (diskRim d) = e.mark)
    {t : unitInterval} (ht : t < 1) (z : Square) : d (radialDisk (t,z)) ∉ e.mark := by
  rw [← hm]
  rintro ⟨w,hw⟩
  have he : (includeSquare w).val = (radialDisk (t,z)).val :=
    congrArg (fun u : Disk => u.val) (hd hw)
  have hw1 := mem_sphere_zero_iff_norm.mp w.property
  have hn : (1 : ℝ) = t := hw1.symm.trans ((congrArg norm he).trans (radialDisk_norm t z))
  exact (show (t : ℝ) < 1 from ht).ne hn.symm

/-- For an embedded spanning disk and any tube about its rim, a simple graph
over the longitudinal circle contracts in the exterior. The contraction lies
in the union of the tube and the original disk image. -/
theorem compressing_longitude {U : Set R3} (he : e.carrier ⊆ U) (hu : range d ⊆ U)
    (hd : Injective d) (hm : range (fun z : Square => d (includeSquare z)) = e.mark) :
    ∃ (μ : C(Square,Square)) (y : ↥(U \ interior e.carrier)),
      ((relativeRim e he).comp ((ContinuousMap.id Square).prodMk μ)).Homotopic (.const _ y) := by
  let j := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (collarLongitude_bijective e d hd hm)) (collarLongitude e d hm).continuous
  obtain ⟨a,ha,hcollar⟩ := uniform_rim_collar e d hm
  let sample : C(unitInterval × Square, R3) := d.comp radialDisk
  let high (p : unitInterval × Square) : unitInterval × Square := (max a p.1,p.2)
  let low (p : unitInterval × Square) : unitInterval × Square := (min a p.1,p.2)
  have hcH : Continuous high := (continuous_const.max continuous_fst).prodMk continuous_snd
  have hcL : Continuous low := (continuous_const.min continuous_fst).prodMk continuous_snd
  let outer : C(unitInterval × Square,e.carrier) :=
    ⟨fun p => ⟨sample (high p), hcollar _ (le_max_left ..) p.2⟩,
      (sample.continuous.comp hcH).subtype_mk _⟩
  let inner : C(unitInterval × Square, ↥(U \ e.mark)) :=
    ⟨fun p => ⟨sample (low p),hu (mem_range_self _),
      inside_avoids_mark e d hd hm ((min_le_left ..).trans_lt ha) _⟩,
      (sample.continuous.comp hcL).subtype_mk _⟩
  let seam : C(Square, {x : e.carrier // x.val ∉ e.mark}) :=
    ⟨fun z => ⟨⟨sample (a,z),hcollar a le_rfl z⟩,inside_avoids_mark e d hd hm ha z⟩,
      ((sample.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _).subtype_mk _⟩
  let A := (chartAngles e).comp seam
  let f := (relativeRim e he).comp A
  let g := (relativeRim e he).comp ((j : C(_, _)).prodMk (ContinuousMap.snd.comp A))
  let short := (relativeExterior e he).comp inner
  let origin : Disk := ⟨0, by simp⟩
  let y0 : ↥(U \ e.mark) := ⟨d origin,hu (mem_range_self _),by
    have z : Square := ⟨(1,1), by norm_num [Prod.norm_def, mem_sphere_zero_iff_norm]⟩
    have hz := inside_avoids_mark e d hd hm (t := 0) zero_lt_one z
    rwa [show radialDisk (0,z) = origin from Subtype.ext (radialDisk_zero z)] at hz⟩
  let y := relativeExterior e he y0
  have cap : (.const _ y : C(Square,_)).Homotopy f := {
    toContinuousMap := short
    map_zero_left := by
      intro z
      apply congrArg (relativeExterior e he)
      apply Subtype.ext
      change d (radialDisk (min a 0,z)) = d origin
      rw [min_eq_right (show (0 : unitInterval) ≤ a from a.property.1)]
      exact congrArg d (Subtype.ext (radialDisk_zero z))
    map_one_left := by
      intro z
      have hh : inner (1,z) = ⟨sample (a,z),hu (mem_range_self _),inside_avoids_mark e d hd hm ha z⟩ := by
        apply Subtype.ext
        change sample (min a 1,z) = _
        rw [min_eq_left (show a ≤ (1 : unitInterval) from a.property.2)]
      change relativeExterior e he (inner (1,z)) = _
      rw [hh, relativeExterior_on e he _ (hcollar a le_rfl z)]
      rfl }
  let longitudes := ContinuousMap.fst.comp ((chartCoordinates e : C(e.carrier, Square × Disk)).comp outer)
  let torusStrip := longitudes.prodMk (ContinuousMap.snd.comp (A.comp ContinuousMap.snd))
  have strip : f.Homotopy g := {
    toContinuousMap := (relativeRim e he).comp torusStrip
    map_zero_left := by
      intro z
      apply congrArg (relativeRim e he)
      refine Prod.ext ?_ rfl
      apply congrArg (fun x => (chartCoordinates e x).1)
      apply Subtype.ext
      change sample (max a 0,z) = sample (a,z)
      rw [max_eq_left (show (0 : unitInterval) ≤ a from a.property.1)]
    map_one_left := by
      intro z
      apply congrArg (relativeRim e he)
      refine Prod.ext ?_ rfl
      apply congrArg (fun x => (chartCoordinates e x).1)
      apply Subtype.ext
      change d (radialDisk (max a 1,z)) = d (includeSquare z)
      rw [max_eq_right (show a ≤ (1 : unitInterval) from a.property.2),radialDisk_one] }
  have contraction : g.Homotopic (.const _ y) := ⟨strip.symm.trans cap.symm⟩
  let μ := (ContinuousMap.snd.comp A).comp (j.symm : C(Square,Square))
  refine ⟨μ,y,?_⟩
  have h := contraction.comp (ContinuousMap.Homotopic.refl (j.symm : C(Square,Square)))
  have eq : g.comp (j.symm : C(Square,Square)) = (relativeRim e he).comp ((ContinuousMap.id Square).prodMk μ) := by
    ext z : 1
    apply congrArg (relativeRim e he)
    exact Prod.ext (j.apply_symm_apply z) rfl
  exact eq ▸ h

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
