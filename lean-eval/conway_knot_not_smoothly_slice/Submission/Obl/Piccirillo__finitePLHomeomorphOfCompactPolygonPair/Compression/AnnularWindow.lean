-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/AnnularWindow.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.LongitudeWindow

/-! Angular windows confine the boundary of an exterior disk to an embedded
open annulus of arbitrarily small angular width on a single torus level. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Metric Function Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralTorus
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary

private def circleSquare : Circle ≃ₜ Square :=
  (AddCircle.homeomorphCircle (by norm_num : (1:ℝ) ≠ 0)).symm.trans Submission.Lib.SolidTorusSlopes.squareParam

private def graphRotation (μ : C(Square,Square)) : Square × Circle ≃ₜ Rim where
  toFun p := (p.1,circleSquare (circleSquare.symm (μ p.1) * p.2))
  invFun p := (p.1,circleSquare.symm p.2 * (circleSquare.symm (μ p.1))⁻¹)
  left_inv := by intro ⟨a,b⟩; simp
  right_inv := by intro ⟨a,b⟩; simp
  continuous_toFun := continuous_fst.prodMk (circleSquare.continuous.comp
    ((circleSquare.symm.continuous.comp (μ.continuous.comp continuous_fst)).mul continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    ((circleSquare.symm.continuous.comp continuous_snd).mul
      (circleSquare.symm.continuous.comp (μ.continuous.comp continuous_fst)).inv)

def longitudeBand (μ : C(Square,Square)) (δ : ℝ) : C(Square × Ioo (-δ) δ,Rim) :=
  (graphRotation μ : C(_, _)).comp
    ⟨Prod.map id (fun x : Ioo (-δ) δ => Circle.exp x.val),
      continuous_id.prodMap (Circle.exp.continuous.comp continuous_subtype_val)⟩

theorem longitudeBand_open (μ : C(Square,Square)) {δ : ℝ} (hδ : δ ≤ Real.pi) :
    IsOpenEmbedding (longitudeBand μ δ) := by
  have h := Circle.isCoveringMap_exp.isLocalHomeomorph.comp
    (isOpen_Ioo (a := -δ) (b := δ)).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have inj : Injective (fun x : Ioo (-δ) δ => Circle.exp x.val) :=
    fun x y h => Subtype.ext ((Circle.bijOn_exp_Ioo_centeredArc hδ).injOn x.property y.property h)
  exact (graphRotation μ).isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap (h.isOpenEmbedding_of_injective inj))

theorem longitudeBand_center (μ : C(Square,Square)) {δ : ℝ} (hδ : 0 < δ) (z : Square) :
    longitudeBand μ δ (z,⟨0,neg_lt_zero.mpr hδ,hδ⟩) = (z,μ z) := by
  change (z,circleSquare (circleSquare.symm (μ z) * Circle.exp 0)) = _
  simp

theorem tubeShell_embedding {D : Set R3} (e : Chart D) {r : unitInterval} (hr : 0 < r) :
    IsEmbedding (tubeShell e r) :=
  ((tubeShell e r).continuous.isClosedEmbedding (tubeShell_injective e hr)).isEmbedding

/-- A disk with an essential rim, in an open ambient set meeting the chosen
torus *exactly* in the specified annular window. -/
theorem proper_longitude_in_band {D U : Set R3} (e : Chart D) (ho : IsOpen U)
    (he : e.carrier ⊆ U) (d : C(Disk,R3)) (hu : range d ⊆ U) (hd : Injective d)
    (hm : range (fun z : Square => d (includeSquare z)) = e.mark)
    (r : unitInterval) (h0 : 0 < r) (h1 : r < 1) {δ : ℝ} (hδ : 0 < δ) (hπ : δ ≤ Real.pi) :
    ∃ (μ : C(Square,Square)) (f : C(Disk,R3)) (O : Set R3), IsOpen O ∧ O ⊆ U ∧
      range f ⊆ O ∧ (O ∩ range (tubeShell e r) = range ((tubeShell e r).comp (longitudeBand μ δ))) ∧
      (∀ z, f (includeSquare z) = tubeShell e r (z,μ z)) ∧
      (∀ w, f w ∈ range (tubeShell e r) ↔ ‖w.val‖ = 1) ∧
      ¬ ∃ c : C(Disk,range (tubeShell e r)), ∀ z, (c (includeSquare z)).val = f (includeSquare z) := by
  obtain ⟨μ,f,into,rim,contact⟩ := proper_longitude_disk e he d hu hd hm r h1
  let shell := tubeShell e r
  let band := longitudeBand μ δ
  obtain ⟨V,openV,hV⟩ := (tubeShell_embedding e h0).toIsInducing.image_eq_isOpen_inter_range
    (longitudeBand_open μ hπ).isOpen_range
  have bandEq : range (shell.comp band) = V ∩ range shell := (range_comp shell band).trans hV
  have closed := (isCompact_range shell.continuous).isClosed
  let O := U \ (range shell \ V)
  have shellU : range shell ⊆ U := range_subset_iff.mpr (fun a => he (tubeShell_mem_carrier e r a))
  have along : ∀ z, f (includeSquare z) ∈ V := by
    intro z
    apply (show range (shell.comp band) ⊆ V from bandEq ▸ inter_subset_left)
    refine ⟨(z,⟨0,neg_lt_zero.mpr hδ,hδ⟩),?_⟩
    change shell (band _) = _
    rw [show band (z,⟨0,neg_lt_zero.mpr hδ,hδ⟩) = (z,μ z) from longitudeBand_center μ hδ z,rim]
  refine ⟨μ,f,O,ho.sdiff (closed.sdiff openV),sdiff_subset,?_,?_,rim,contact,?_⟩
  · rintro _ ⟨w,rfl⟩
    refine ⟨into (mem_range_self _),?_⟩
    rintro ⟨hs,hn⟩
    have hw := (contact w).mp hs
    let z : Square := ⟨w.val,mem_sphere_zero_iff_norm.mpr hw⟩
    exact hn (along z)
  · rw [bandEq]
    ext x
    change (x ∈ U ∧ ¬ (x ∈ range shell ∧ x ∉ V)) ∧ x ∈ range shell ↔ x ∈ V ∧ x ∈ range shell
    exact ⟨fun ⟨⟨_,hn⟩,hs⟩ => ⟨not_not.mp (fun h => hn ⟨hs,h⟩),hs⟩,
      fun ⟨hv,hs⟩ => ⟨⟨shellU hs,fun h => h.2 hv⟩,hs⟩⟩
  · rintro ⟨c,hc⟩
    let inc : range shell ⊆ e.carrier := range_subset_iff.mpr (tubeShell_mem_carrier e r)
    exact tube_graph_essential e r μ ⟨(ContinuousMap.inclusion inc).comp c,fun z => (hc z).trans (rim z)⟩

/-- Once a loop is confined to this annulus, its longitude extends across a
disk if and only if the entire loop extends in the torus, and the extension
can in fact be made in the same annulus. -/
theorem longitudeBand_filling (μ : C(Square,Square)) {δ : ℝ} (hδ : 0 < δ)
    (c : C(Square,Square × Ioo (-δ) δ)) :
    (∃ a : C(Disk,Square), ∀ z, a (includeSquare z) = (c z).1) ↔
    ∃ b : C(Disk,Rim), range b ⊆ range (longitudeBand μ δ) ∧
      ∀ z, b (includeSquare z) = longitudeBand μ δ (c z) := by
  constructor
  · rintro ⟨a,ha⟩
    let T := Ioo (-δ) δ
    let o : T := ⟨0,neg_lt_zero.mpr hδ,hδ⟩
    let v (p : unitInterval × Square) : T :=
      ⟨AffineMap.lineMap (0:ℝ) ((c p.2).2.val) (p.1:ℝ),(convex_Ioo ..).lineMap_mem o.property
        (c p.2).2.property p.1.property⟩
    have cv : Continuous v := by
      apply Continuous.subtype_mk
      simp only [AffineMap.lineMap_apply_module]
      fun_prop
    obtain ⟨t,ht⟩ := disk_of_cone ⟨v,cv⟩ (fun x y => Subtype.ext
      ((AffineMap.lineMap_apply_zero ..).trans (AffineMap.lineMap_apply_zero ..).symm))
    have edge (z : Square) : t (includeSquare z) = (c z).2 :=
      (congrArg t (radialDisk_one z).symm).trans ((ht (1,z)).trans (Subtype.ext (AffineMap.lineMap_apply_one ..)))
    refine ⟨(longitudeBand μ δ).comp (a.prodMk t),fun _ hx => ?_,fun z => ?_⟩
    · obtain ⟨w,rfl⟩ := hx
      exact mem_range_self _
    · apply congrArg (longitudeBand μ δ)
      exact Prod.ext (ha z) (edge z)
  · rintro ⟨b,_,hb⟩
    exact ⟨ContinuousMap.fst.comp b,fun z => congrArg Prod.fst (hb z)⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
