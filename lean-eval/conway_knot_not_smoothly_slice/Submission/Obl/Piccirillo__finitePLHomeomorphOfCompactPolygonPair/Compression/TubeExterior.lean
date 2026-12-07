-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/TubeExterior.lean.
import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Winding
import Submission.Lib.TorusChartGluing

/-! Radial projection of a punctured charted tube onto its boundary, extended
over the entire polygon complement by fixing the exterior. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Metric LeanEval.KnotTheory
open Submission.Lib.PolyhedralTorus Submission.Lib.TorusChartGluing
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary

variable {D : Set R3} (e : Chart D)

def chartCoordinates : e.carrier ≃ₜ Square × Disk := e.param.symm.trans coordinates

private theorem chart_isImage : e.coord.IsImage tube e.carrier :=
  fun {_} hx => e.coord.injOn.mem_image_iff e.definedOn hx

private theorem rim_frontier (a : Rim) : (e.param (rimPoint a)).val ∈ frontier e.carrier :=
  ((chart_isImage e).frontier (e.definedOn (rimPoint a).property)).mpr (rimPoint_frontier a)

/-- The product angular coordinates on the tube boundary, regarded as points of its exterior. -/
def chartRim : C(Rim, ↥(interior e.carrier)ᶜ) where
  toFun a := ⟨e.param (rimPoint a), (rim_frontier e a).2⟩
  continuous_toFun := by
    have hc : Continuous rimPoint := coordinates.symm.continuous.comp
      (continuous_radial.comp (continuous_const.prodMk continuous_id))
    exact (continuous_subtype_val.comp (e.param.continuous.comp hc)).subtype_mk _

theorem chartRim_injective : Function.Injective (chartRim e) := by
  intro a b hab
  have hv : (e.param (rimPoint a)).val = (e.param (rimPoint b)).val := congrArg (fun y : ↥(interior e.carrier)ᶜ => y.val) hab
  have h := e.param.injective (Subtype.ext hv)
  have hr := coordinates.symm.injective h
  refine Prod.ext (congrArg (fun p : Square × Disk => p.1) hr) (Subtype.ext ?_)
  have hs : (1 : ℝ) • a.2.val = (1 : ℝ) • b.2.val :=
    congrArg (fun p : Square × Disk => p.2.val) hr
  simpa only [one_smul] using hs

theorem chart_fiber_zero_iff (x : e.carrier) :
    (chartCoordinates e x).2.val = 0 ↔ x.val ∈ e.mark := by
  let z := e.param.symm x
  have hz : e.coord z = x.val := congrArg Subtype.val (e.param.apply_symm_apply x)
  change (coordinates z).2.val = 0 ↔ _
  rw [← norm_eq_zero, coordinates_depth]
  constructor
  · intro h
    exact ⟨z.val, h, hz⟩
  · rintro ⟨w, hw, he⟩
    have wt : w ∈ tube := (show depth w = 0 from hw).le.trans zero_le_one
    exact e.coord.injOn (e.definedOn wt) (e.definedOn z.property) (he.trans hz.symm) ▸ hw

def directionOnDisk (w : {w : Disk // w.val ≠ 0}) : Square :=
  ⟨‖w.val.val‖⁻¹ • w.val.val, mem_sphere_zero_iff_norm.mpr (by
     rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr w.property)),
       inv_mul_cancel₀ (norm_ne_zero_iff.mpr w.property)])⟩

theorem continuous_directionOnDisk : Continuous directionOnDisk := by
  have hw : Continuous (fun w : {w : Disk // w.val ≠ 0} => w.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact ((hw.norm.inv₀ (fun w => norm_ne_zero_iff.mpr w.property)).smul hw).subtype_mk _

/-- The longitude and normalized normal direction of a point on the punctured chart. -/
def chartAngles : C({x : e.carrier // x.val ∉ e.mark}, Rim) :=
  ⟨fun x => ((chartCoordinates e x.val).1, directionOnDisk
    ⟨(chartCoordinates e x.val).2, fun h => x.property ((chart_fiber_zero_iff e x.val).mp h)⟩), by
    have hc : Continuous (fun x : {x : e.carrier // x.val ∉ e.mark} => chartCoordinates e x.val) :=
      (chartCoordinates e).continuous.comp continuous_subtype_val
    exact hc.fst.prodMk (continuous_directionOnDisk.comp (hc.snd.subtype_mk _))⟩

theorem chartRim_angles_fixed (x : {x : e.carrier // x.val ∉ e.mark})
    (hx : x.val.val ∈ frontier e.carrier) : (chartRim e (chartAngles e x)).val = x.val.val := by
  let z := e.param.symm x.val
  have he : (e.param z).val = x.val.val := congrArg Subtype.val (e.param.apply_symm_apply x.val)
  have hf : (e.param z).val ∈ frontier e.carrier := he.symm ▸ hx
  have ht := ((chart_isImage e).frontier (e.definedOn z.property)).mp hf
  rw [frontier_tube] at ht
  have hn : ‖(coordinates z).2.val‖ = 1 := (coordinates_depth z).trans
    (show depth z.val = 1 from ht)
  have hr : rimPoint (chartAngles e x) = z := by
    apply coordinates.injective
    rw [rimPoint, coordinates.apply_symm_apply]
    refine Prod.ext rfl (Subtype.ext ?_)
    change (1 : ℝ) • (‖(coordinates z).2.val‖⁻¹ • (coordinates z).2.val) = _
    simp [hn]
  exact (congrArg (fun w : tube => (e.param w).val) hr).trans he

/-- Project inside the tube and leave exterior points fixed. -/
def pushToExterior (x : ↥e.markᶜ) : ↥(interior e.carrier)ᶜ := by
  classical
  exact if h : x.val ∈ e.carrier then chartRim e (chartAngles e ⟨⟨x.val,h⟩,x.property⟩)
  else ⟨x.val, fun hi => h (interior_subset hi)⟩

theorem pushToExterior_on (x : ↥e.markᶜ) (hx : x.val ∈ e.carrier) :
    pushToExterior e x = chartRim e (chartAngles e ⟨⟨x.val,hx⟩,x.property⟩) :=
  by simp [pushToExterior,hx]

theorem pushToExterior_fixed (x : ↥e.markᶜ) (hx : x.val ∉ interior e.carrier) :
    (pushToExterior e x).val = x.val := by
  by_cases h : x.val ∈ e.carrier
  · rw [pushToExterior_on e x h]
    exact chartRim_angles_fixed e _ ⟨subset_closure h,hx⟩
  · simp [pushToExterior,h]

theorem continuous_pushToExterior : Continuous (pushToExterior e) := by
  let S := (Subtype.val ⁻¹' e.carrier : Set ↥e.markᶜ)
  let E := (Subtype.val ⁻¹' (interior e.carrier)ᶜ : Set ↥e.markᶜ)
  have hs : IsClosed S := (chart_carrier_compact e).isClosed.preimage continuous_subtype_val
  have ht : IsClosed E := isOpen_interior.isClosed_compl.preimage continuous_subtype_val
  have hin : ContinuousOn (pushToExterior e) S := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let inc (x : S) : {x : e.carrier // x.val ∉ e.mark} := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
    have hi : Continuous inc := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      (fun x : S => x.property)).subtype_mk _
    exact ((chartRim e).continuous.comp ((chartAngles e).continuous.comp hi)).congr
      (fun x => (pushToExterior_on e x.val x.property).symm)
  have hout : ContinuousOn (pushToExterior e) E := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun x : E => x.property)).congr
      (fun x => Subtype.ext (pushToExterior_fixed e x.val x.property).symm)
  have cover : S ∪ E = univ := eq_univ_of_forall fun x =>
    (em (x.val ∈ e.carrier)).imp_right fun h hi => h (interior_subset hi)
  exact continuousOn_univ.mp (cover ▸ hin.union_of_isClosed hout hs ht)

/-- The same retraction inside any prescribed set containing the tube. -/
def relativeExterior {U : Set R3} (he : e.carrier ⊆ U) :
    C(↥(U \ e.mark), ↥(U \ interior e.carrier)) := by
  let inc : C(↥(U \ e.mark), ↥e.markᶜ) :=
    ContinuousMap.inclusion (fun _ hx => hx.2)
  let r := (⟨pushToExterior e, continuous_pushToExterior e⟩ : C(_, _)).comp inc
  have inside (x : ↥(U \ e.mark)) : (r x).val ∈ U := by
    by_cases h : x.val ∈ e.carrier
    · change (pushToExterior e (inc x)).val ∈ U
      rw [pushToExterior_on e (inc x) h]
      exact he (e.param _).property
    · change (pushToExterior e (inc x)).val ∈ U
      rw [pushToExterior_fixed e (inc x) (fun hi => h (interior_subset hi))]
      exact x.property.1
  exact ⟨fun x => ⟨(r x).val, inside x, (r x).property⟩,
    (continuous_subtype_val.comp r.continuous).subtype_mk _⟩

def relativeRim {U : Set R3} (he : e.carrier ⊆ U) :
    C(Rim, ↥(U \ interior e.carrier)) :=
  ⟨fun a => ⟨(chartRim e a).val, he (e.param _).property, (chartRim e a).property⟩,
    (continuous_subtype_val.comp (chartRim e).continuous).subtype_mk _⟩

theorem relativeRim_injective {U : Set R3} (he : e.carrier ⊆ U) :
    Function.Injective (relativeRim e he) :=
  fun _ _ h => chartRim_injective e (Subtype.ext (congrArg
    (fun x : ↥(U \ interior e.carrier) => x.val) h))

theorem relativeExterior_on {U : Set R3} (he : e.carrier ⊆ U)
    (x : ↥(U \ e.mark)) (hx : x.val ∈ e.carrier) :
    relativeExterior e he x = relativeRim e he (chartAngles e ⟨⟨x.val,hx⟩,x.property.2⟩) :=
  Subtype.ext (congrArg (fun y : ↥(interior e.carrier)ᶜ => y.val)
    (pushToExterior_on e ⟨x.val,x.property.2⟩ hx))

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
