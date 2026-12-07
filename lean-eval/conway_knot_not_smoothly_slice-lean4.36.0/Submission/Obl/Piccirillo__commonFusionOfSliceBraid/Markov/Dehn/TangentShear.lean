import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.ChangeCoordinates

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower.RelativeNeighborhoodMesh

open Function Set Filter Topology LeanEval.KnotTheory
open Lib.LiftedPolyhedra Lib.LiftedPolyhedra.MarkedWeights

attribute [local instance] finiteVertex decideVertex
variable {Y ι : Type} [TopologicalSpace Y] {q : Y → R3} {S U : Set Y} {P : ι → Set R3}
variable (T : RelativeNeighborhoodMesh q S U P)

private theorem realization_open_embedding {O : Set (body T.faces)} (op : IsOpen O)
    (inside : ∀ w ∈ O, (T.chart w).val ∈ interior T.patch) :
    IsOpenEmbedding (fun w : O => (T.chart w.val).val) := by
  let f (w : O) := (T.chart w.val).val
  refine ⟨IsEmbedding.subtypeVal.comp (T.chart.isEmbedding.comp IsEmbedding.subtypeVal),?_⟩
  obtain ⟨G,og,eq⟩ := isOpen_induced_iff.mp (T.chart.isOpenMap _ op)
  have image : range f = interior T.patch ∩ G := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨inside w.val w.property,eq.symm.subset (mem_image_of_mem T.chart w.property)⟩
    · rintro ⟨hz,hg⟩
      obtain ⟨w,ow,hw⟩ := eq.subset (show (⟨z,interior_subset hz⟩ : T.patch) ∈ Subtype.val ⁻¹' G from hg)
      exact ⟨⟨w,ow⟩,congrArg Subtype.val hw⟩
  exact image ▸ isOpen_interior.inter og

/-- Linearize the mixed marked weight by transferring weight along an edge
of the physical wall. The shear leaves the transverse wall height fixed. -/
theorem tangent_shear_chart (hq : IsLocalHomeomorph q) (χ : R3 ≃ₜ R3) (n : R3 →ᵃ[ℝ] ℝ)
    (w : body T.faces) (mix : mass T.marked w.val ∈ Ioo (0:ℝ) 1)
    (coords : ∀ᶠ z : body T.faces in 𝓝 w, χ (q (T.chart z).val) = evaluate (χ ∘ T.pos) z.val)
    (wall : ∀ i, 0 < w.val i → n (χ (T.pos i)) = 0) :
    ∃ (e : OpenPartialHomeomorph Y R3) (L : R3 →L[ℝ] ℝ) (k : ℝ) (v : R3),
      L v = 1 ∧ n.linear v = 0 ∧ (T.chart w).val ∈ e.source ∧
      ∀ᶠ z in 𝓝 (T.chart w).val, L (e z) = T.height z+k ∧ n (e z) = n (χ (q z)) := by
  classical
  let p := χ ∘ T.pos
  let y := (T.chart w).val
  obtain ⟨a,am,b,bm,pa,pb⟩ := opposite_vertices (show w.val ∈ band T.faces T.marked from ⟨w.property,mix⟩)
  obtain ⟨s,hs,ws⟩ := mem_iUnion₂.mp w.property
  have ab : a ≠ b := fun h => bm (h ▸ am)
  have sa : a ∈ s := by_contra (fun no => pa.ne' (ws.2 a no))
  have sb : b ∈ s := by_contra (fun no => pb.ne' (ws.2 b no))
  let v := p a-p b
  have dv : v ≠ 0 := sub_ne_zero.mpr (fun eq => ab (congrArg Subtype.val ((T.independent s hs).injective
    (show T.pos (⟨a,sa⟩ : s).val = T.pos (⟨b,sb⟩ : s).val from χ.injective eq))))
  have tan : n.linear v = 0 := (n.linear_apply_vsub (p a) (p b)).trans (by
    change n (χ (T.pos a)) - n (χ (T.pos b)) = 0
    rw [wall a pa,wall b pb,sub_self])
  obtain ⟨l,_,hl⟩ := exists_dual_vector'' ℝ v
  let L := ‖v‖⁻¹ • l
  have dL : L v = 1 := by simp [L,hl,norm_ne_zero_iff.mpr dv]
  let k := L (evaluate p w.val) - mass T.marked w.val
  let H := shearHeight T.marked p L k
  have center : H w.val = 0 := by simp [H,shearHeight,k]
  have ch : Continuous H := continuous_shearHeight ..
  have law := shearHeight_transfer p L k am bm dL
  let D := shearDomain T.faces a b H
  let R := shearDomain T.faces a b (-H)
  let h := weightShear T.faces ab H ch law
  let w' : D := ⟨w,pa,pb,by simpa [center] using pa,by simpa [center] using pb⟩
  have fix : (h w').val = w := by
    apply Subtype.ext
    rw [show (h w').val.val = transfer a b (H w.val) w.val from weightShear_apply ..,center]
    simp [transfer]
  have interior' (u : body T.faces) (hu : 0 < u.val a) : (T.chart u).val ∈ interior T.patch :=
    (T.positiveStar u (hu.trans_le (Finset.single_le_sum (fun i _ => (body_simplex u.property).1 i) am))).1
  let f (z : D) := (T.chart z.val).val
  let g (z : R) := (T.chart z.val).val
  have of' : IsOpenEmbedding f := T.realization_open_embedding (isOpen_shearDomain T.faces a b ch) (fun z hz => interior' z hz.1)
  have og : IsOpenEmbedding g := T.realization_open_embedding (isOpen_shearDomain T.faces a b ch.neg) (fun z hz => interior' z hz.1)
  let : Nonempty D := ⟨w'⟩
  let f' := of'.toOpenPartialHomeomorph f
  have localG : IsLocalHomeomorph (χ ∘ q ∘ g ∘ h) :=
    χ.isOpenEmbedding.isLocalHomeomorph.comp (hq.comp (og.isLocalHomeomorph.comp h.isLocalHomeomorph))
  obtain ⟨u,wu,eq⟩ := localG w'
  let e := f'.symm.trans u
  have fe (z : D) : f'.symm (f z) = z := of'.toOpenPartialHomeomorph_left_inv f
  have fy : f'.symm y = w' := fe w'
  have target : y ∈ f'.target := by
    rw [show f'.target = range f from of'.toOpenPartialHomeomorph_target f]
    exact ⟨w',rfl⟩
  have src : y ∈ e.source := ⟨target,show f'.symm y ∈ u.source from fy.symm ▸ wu⟩
  have cx : ContinuousAt f'.symm y := f'.continuousAt_symm target
  have c0 : ContinuousAt (fun z => (f'.symm z).val) y := continuous_subtype_val.continuousAt.comp cx
  have c1 : ContinuousAt (fun z => (h (f'.symm z)).val) y :=
    continuous_subtype_val.continuousAt.comp (h.continuous.continuousAt.comp cx)
  have before := c0.tendsto.eventually (show ∀ᶠ z : body T.faces in 𝓝 (f'.symm y).val,
    χ (q (T.chart z).val) = evaluate p z.val by rw [fy]; exact coords)
  have after := c1.tendsto.eventually (show ∀ᶠ z : body T.faces in 𝓝 (h (f'.symm y)).val,
    χ (q (T.chart z).val) = evaluate p z.val by rw [fy,fix]; exact coords)
  refine ⟨e,L,k,v,dL,tan,src,?_⟩
  filter_upwards [e.open_source.mem_nhds src,before,after] with z hz hz0 hz1
  let x := f'.symm z
  have fx : f x = z := f'.right_inv hz.1
  have ev : e z = evaluate p (transfer a b (H x.val.val) x.val.val) := by
    change u x = _
    rw [← eq]
    change χ (q (T.chart (h x).val).val) = _
    exact hz1.trans (congrArg (evaluate p) (weightShear_apply ..))
  have base : evaluate p x.val.val = χ (q z) := hz0.symm.trans (congrArg (χ ∘ q) fx)
  have massEq : mass T.marked x.val.val = T.height z := (ambientMass_apply T.chart T.marked x.val).symm.trans (congrArg T.height fx)
  rw [ev,evaluate_transfer]
  constructor
  · rw [map_add,map_smul,show L (p a-p b) = 1 from dL,smul_eq_mul,mul_one,← massEq]
    change _ + (mass T.marked x.val.val - L (evaluate p x.val.val) + k) = _
    ring
  · rw [add_comm,← vadd_eq_add,AffineMap.map_vadd,map_smul,show n.linear (p a - p b) = 0 from tan,smul_zero,zero_vadd,base]

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower.RelativeNeighborhoodMesh
