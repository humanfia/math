-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/TubeRestriction.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/TubeRestriction.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/TubeRestriction.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.ProjectedTube

/-! Arbitrarily small closed product neighborhoods inside one fixed marked tube. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology Filter Metric
open SpatialPrism (square)

noncomputable section

theorem square_mono {δ ε : ℝ} (h : δ ≤ ε) : square δ ⊆ square ε :=
  Set.prod_mono (Icc_subset_Icc (neg_le_neg h) h) (Icc_subset_Icc (neg_le_neg h) h)

namespace ProjectedTube

variable {Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : Y → E} {K P : Set Y} {ε δ : ℝ} (T : ProjectedTube q K P ε)

/-- The subspace of the given tube occupying the indicated smaller square. -/
def innerTube (δ : ℝ) : Set Y := Subtype.val '' {y : P | (T.chart.symm y).val.2 ∈ square δ}

theorem inner_sub : T.innerTube δ ⊆ P := by
  rintro _ ⟨y,_,rfl⟩
  exact y.property

theorem inner_coordinates (x : T.innerTube δ) :
    (T.chart.symm ⟨x.val,T.inner_sub x.property⟩).val.2 ∈ square δ := by
  obtain ⟨y,hy,eq⟩ := x.property
  exact (show y = ⟨x.val,T.inner_sub x.property⟩ from Subtype.ext eq) ▸ hy

def shrink (small : δ ≤ ε) : ProjectedTube q K (T.innerTube δ) δ := by
  let widen (x : K ×ˢ square δ) : K ×ˢ square ε := ⟨x.val,x.property.1,square_mono small x.property.2⟩
  let inc (y : T.innerTube δ) : P := ⟨y.val,T.inner_sub y.property⟩
  let narrow (y : T.innerTube δ) : K ×ˢ square δ := ⟨(T.chart.symm (inc y)).val,
    (T.chart.symm (inc y)).property.1,T.inner_coordinates y⟩
  have hit (x : K ×ˢ square δ) : (T.chart (widen x)).val ∈ T.innerTube δ := by
    refine ⟨T.chart (widen x),?_,rfl⟩
    change (T.chart.symm (T.chart (widen x))).val.2 ∈ square δ
    rw [T.chart.symm_apply_apply]
    exact x.property.2
  let fw (x : K ×ˢ square δ) : T.innerTube δ := ⟨(T.chart (widen x)).val,hit x⟩
  let chart : (K ×ˢ square δ) ≃ₜ T.innerTube δ := {
    toFun := fw
    invFun := narrow
    left_inv x := Subtype.ext (congrArg (fun z : K ×ˢ square ε => z.val) (T.chart.symm_apply_apply (widen x)))
    right_inv y := Subtype.ext (congrArg (fun z : P => z.val) (T.chart.apply_symm_apply (inc y)))
    continuous_toFun := (continuous_subtype_val.comp (T.chart.continuous.comp
      (continuous_subtype_val.subtype_mk (fun x : K ×ˢ square δ => (widen x).property)))).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp (T.chart.symm.continuous.comp
      (continuous_subtype_val.subtype_mk (fun y : T.innerTube δ => (inc y).property)))).subtype_mk _ }
  refine ⟨chart,?_,?_⟩
  · obtain ⟨F,hF⟩ := T.forward
    exact ⟨F,fun x => hF (widen x)⟩
  · obtain ⟨G,hG⟩ := T.backward
    exact ⟨G,fun x => hG (inc x)⟩

theorem shrink_axes (small : δ ≤ ε) (y : T.innerTube δ) :
    ((T.shrink small).chart.symm y).val = (T.chart.symm ⟨y.val,T.inner_sub y.property⟩).val := rfl

theorem compact_inner (compact : IsCompact K) (small : δ ≤ ε) : IsCompact (T.innerTube δ) := by
  let := isCompact_iff_compactSpace.mp (compact.prod (show IsCompact (square δ) from isCompact_Icc.prod isCompact_Icc))
  let := (T.shrink small).chart.compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

/-- A compact marked core fits arbitrarily small square subtubes inside any
given open neighborhood of its central values. The axial coordinates agree
throughout between every such subtube and its original tube. -/
theorem eventually_inner_subset (compact : IsCompact K) (pos : 0 ≤ ε) {U : Set Y}
    (op : IsOpen U) (center : ∀ x : K, (T.chart ⟨(x.val,0),x.property,
      (show (0:ℝ × ℝ) ∈ square ε from ⟨⟨neg_nonpos.mpr pos,pos⟩,neg_nonpos.mpr pos,pos⟩)⟩).val ∈ U) :
    ∀ᶠ δ in 𝓝 (0:ℝ), T.innerTube δ ⊆ U := by
  let O := (fun x : K ×ˢ square ε => (T.chart x).val) ⁻¹' U
  have openO : IsOpen O := op.preimage (continuous_subtype_val.comp T.chart.continuous)
  obtain ⟨V,ov,eq⟩ := isOpen_induced_iff.mp openO
  have base : K ×ˢ ({0} : Set (ℝ × ℝ)) ⊆ V := by
    rintro ⟨x,w⟩ ⟨hx,hw⟩
    obtain rfl := mem_singleton_iff.mp hw
    let y : K ×ˢ square ε := ⟨(x,0),hx,⟨⟨neg_nonpos.mpr pos,pos⟩,neg_nonpos.mpr pos,pos⟩⟩
    exact (show y ∈ Subtype.val ⁻¹' V from eq ▸ center ⟨x,hx⟩)
  obtain ⟨A,B,_,ob,ka,zeroB,inV⟩ := generalized_tube_lemma compact isCompact_singleton ov base
  obtain ⟨r,hr,into⟩ := Metric.mem_nhds_iff.mp (ob.mem_nhds (zeroB (mem_singleton _)))
  filter_upwards [Iio_mem_nhds hr] with δ hδ y hy
  obtain ⟨x,hx,rfl⟩ := hy
  let z := T.chart.symm x
  have bound : ‖z.val.2‖ ≤ δ := by
    rw [Prod.norm_def]
    exact max_le (abs_le.mpr hx.1) (abs_le.mpr hx.2)
  have inz : z.val ∈ V := inV ⟨ka z.property.1,into (mem_ball_zero_iff.mpr (bound.trans_lt hδ))⟩
  have value : z ∈ O := eq ▸ (show z ∈ Subtype.val ⁻¹' V from inz)
  change (T.chart (T.chart.symm x)).val ∈ U at value
  rwa [T.chart.apply_symm_apply] at value

end ProjectedTube

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
