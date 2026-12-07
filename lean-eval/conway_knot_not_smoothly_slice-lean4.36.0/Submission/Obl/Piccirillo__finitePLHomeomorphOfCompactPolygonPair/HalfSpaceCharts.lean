import Submission.Lib.LiftedPolyhedra

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function Topology LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- Center the normal coordinate of a plane and split off its two tangential coordinates. -/
theorem split_linear_height (L : R3 →L[ℝ] ℝ) (nz : L ≠ 0) (c : ℝ) :
    ∃ h : R3 ≃ₜ ℝ × EuclideanSpace ℝ (Fin 2), ∀ x, (h x).1 = c - L x := by
  have nl : L.toLinearMap ≠ 0 := fun he => nz (ContinuousLinearMap.coe_injective he)
  obtain ⟨v,hv⟩ := LinearMap.surjective nl 1
  change L v = 1 at hv
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero nl
  have dr : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  have dp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  let k : L.ker ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq (by
    change Module.finrank ℝ L.toLinearMap.ker = _
    omega)
  let proj (x : R3) : L.ker := ⟨x - L x • v,by simp [LinearMap.mem_ker,hv]⟩
  have cp : Continuous proj := (continuous_id.sub (L.continuous.smul continuous_const)).subtype_mk _
  let back (u : ℝ × EuclideanSpace ℝ (Fin 2)) := (k.symm u.2).val + (c-u.1) • v
  have cb : Continuous back := (continuous_subtype_val.comp (k.symm.continuous.comp continuous_snd)).add
    ((continuous_const.sub continuous_fst).smul continuous_const)
  let h : R3 ≃ₜ ℝ × EuclideanSpace ℝ (Fin 2) := {
    toFun := fun x => (c - L x,k (proj x))
    invFun := back
    left_inv := fun x => by simp [back,proj]
    right_inv := fun u => by
      have lz : L (k.symm u.2).val = 0 := (k.symm u.2).property
      have hback : L (back u) = c-u.1 := by simp [back,lz,hv]
      apply Prod.ext
      · simp [hback]
      · change k (proj (back u)) = u.2
        rw [show proj (back u) = k.symm u.2 from Subtype.ext (by simp [proj,hback,back])]
        exact k.apply_symm_apply _
    continuous_toFun := (continuous_const.sub L.continuous).prodMk (k.continuous.comp cp)
    continuous_invFun := cb }
  exact ⟨h,fun _ => rfl⟩

/-- Restricting an ambient chart to corresponding subsets gives charts on
the subsets, with no openness assumption on the subsets themselves. -/
theorem chart_on_subset {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] (e : OpenPartialHomeomorph X Z)
    (P : Set X) (Q : Set Z) (law : ∀ x ∈ e.source, x ∈ P ↔ e x ∈ Q) (p : P) (hp : p.val ∈ e.source) :
    ∃ h : OpenPartialHomeomorph P Q, p ∈ h.source := by
  let O := (Subtype.val : P → X) ⁻¹' e.source
  let U := (Subtype.val : Q → Z) ⁻¹' e.target
  let f (x : O) : U := ⟨⟨e x.val.val,(law _ x.property).mp x.val.property⟩,e.map_source x.property⟩
  let g (y : U) : O := ⟨⟨e.symm y.val.val,(law _ (e.map_target y.property)).mpr (by simp [e.right_inv y.property])⟩,
    e.map_target y.property⟩
  have h : O ≃ₜ U := {
    toFun := f
    invFun := g
    left_inv := fun x => Subtype.ext (Subtype.ext (e.left_inv x.property))
    right_inv := fun y => Subtype.ext (Subtype.ext (e.right_inv y.property))
    continuous_toFun := ((e.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
      (fun x : O => x.property)).subtype_mk _).subtype_mk _
    continuous_invFun := ((e.continuousOn_symm.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
      (fun y : U => y.property)).subtype_mk _).subtype_mk _ }
  let : Nonempty O := ⟨⟨p,hp⟩⟩
  let : Nonempty U := ⟨f ⟨p,hp⟩⟩
  have op : IsOpen O := e.open_source.preimage continuous_subtype_val
  have ou : IsOpen U := e.open_target.preimage continuous_subtype_val
  let src := op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : O → P)
  let tgt := ou.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → Q)
  refine ⟨src.symm.trans (h.transOpenPartialHomeomorph tgt),?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨?_,show h (src.symm p) ∈ tgt.source from mem_univ _⟩
  change p ∈ src.target
  rw [show src.target = range Subtype.val from op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_target _]
  exact mem_range.mpr ⟨⟨p,hp⟩,rfl⟩

/-- Actual plane charts on the frontier of a region with ambient half-space charts. -/
theorem HasHalfSpaceCharts.frontier_charted {Y : Type*} [TopologicalSpace Y] {S : Set Y} (charts : HasHalfSpaceCharts S) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2)) (frontier S)) := by
  classical
  let E := EuclideanSpace ℝ (Fin 2)
  let Q : Set (ℝ × E) := {u | u.1 = 0}
  let plane : Q ≃ₜ E := {
    toFun := fun z => z.val.2
    invFun := fun x => ⟨(0,x),rfl⟩
    left_inv := fun z => Subtype.ext (Prod.ext z.property.symm rfl)
    right_inv := fun _ => rfl
    continuous_toFun := continuous_snd.comp continuous_subtype_val
    continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _ }
  have atEach (y : frontier S) : ∃ h : OpenPartialHomeomorph (frontier S) E, y ∈ h.source := by
    obtain ⟨e,L,c,nz,ey,law⟩ := charts y.val y.property
    obtain ⟨u,first⟩ := split_linear_height L nz c
    let e' := e.transHomeomorph u
    have matchSet (z) (hz : z ∈ e'.source) : z ∈ frontier S ↔ e' z ∈ Q := by
      change z ∈ frontier S ↔ (u (e z)).1 = 0
      rw [first,(law z hz).2,sub_eq_zero,eq_comm]
    obtain ⟨h,hy⟩ := chart_on_subset e' (frontier S) Q matchSet y ey
    exact ⟨h.transHomeomorph plane,hy⟩
  choose h member using atEach
  exact ⟨⟨range h,h,member,mem_range_self⟩⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
