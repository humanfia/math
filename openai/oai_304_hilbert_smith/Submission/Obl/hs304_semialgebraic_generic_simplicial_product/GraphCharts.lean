import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Constructions.SumProd

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set Filter Topology

noncomputable section

/-- A relation that is locally the graph of a continuous function has a
projection chart. The statement permits unrelated components away from the
specified neighborhood. -/
theorem graph_projection_chart {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (R : Set (X × Y)) (z : R) (g : X → Y)
    (U : Set X) (hU : IsOpen U) (hzU : z.val.1 ∈ U)
    (hg : ContinuousOn g U) (hgR : ∀ x ∈ U, (x, g x) ∈ R)
    (hg₀ : g z.val.1 = z.val.2)
    (T : Set (X × Y)) (hT : IsOpen T) (hzT : z.val ∈ T)
    (huniq : ∀ w ∈ T, w ∈ R → g w.1 = w.2) :
    ∃ e : OpenPartialHomeomorph R X,
      z ∈ e.source ∧ (e : R → X) = (fun r => r.val.1) := by
  classical
  let W : Set X := U ∩ (fun x => (x, g x)) ⁻¹' T
  have hW : IsOpen W :=
    (continuousOn_id.prodMk hg).isOpen_inter_preimage hU hT
  have hzW : z.val.1 ∈ W := by
    refine ⟨hzU, ?_⟩
    change (z.val.1, g z.val.1) ∈ T
    rw [hg₀]
    exact hzT
  let p : R → X := fun r => r.val.1
  let S : Set R := p ⁻¹' W ∩ Subtype.val ⁻¹' T
  have hp : Continuous p := continuous_fst.comp continuous_subtype_val
  have hS : IsOpen S := (hW.preimage hp).inter (hT.preimage continuous_subtype_val)
  let q : W → R := fun x => ⟨(x.val, g x.val), hgR x.val x.property.1⟩
  have hq : Continuous q :=
    (continuous_subtype_val.prodMk
      (continuousOn_iff_continuous_domRestrict.mp (hg.mono inter_subset_left))).subtype_mk _
  let q' : X → R := fun x => if hx : x ∈ W then q ⟨x, hx⟩ else z
  have hq' (x : X) (hx : x ∈ W) : q' x = q ⟨x, hx⟩ := dite_eq_left hx
  let e : OpenPartialHomeomorph R X :=
    { toFun := p
      invFun := q'
      source := S
      target := W
      map_source' := fun r hr => hr.1
      map_target' := by
        intro x hx
        rw [hq' x hx]
        exact ⟨hx, hx.2⟩
      left_inv' := by
        intro r hr
        rw [hq' (p r) hr.1]
        apply Subtype.ext
        exact Prod.ext rfl (huniq r.val hr.2 r.property)
      right_inv' := by
        intro x hx
        rw [hq' x hx]
      continuousOn_toFun := hp.continuousOn
      continuousOn_invFun := by
        apply continuousOn_iff_continuous_domRestrict.mpr
        have heq : W.domRestrict q' = q := by
          funext x
          exact hq' x.val x.property
        rw [heq]
        exact hq
      open_source := hS
      open_target := hW }
  exact ⟨e, ⟨hzW, hzT⟩, rfl⟩

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
