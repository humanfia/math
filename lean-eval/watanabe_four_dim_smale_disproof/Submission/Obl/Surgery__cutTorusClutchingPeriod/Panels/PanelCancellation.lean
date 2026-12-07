import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutPanels
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelCoordinates
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CapCancellation
import Submission.Lib.TetrahedronLocalization.Chambers

/- Adapted from this LOT tree, o003, x0014 at dbe9e41, PanelCancellation.lean. -/

/-! # Cancellation of the two cap integrals on the assembled radial cylinder -/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelCancellation

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Set MeasureTheory
open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronTorus
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutPanelMaps
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelCoordinates
open Submission.Obl.Configuration__existsClutchingPropagator (pull_eq_of_value)
open scoped ContDiff Manifold

noncomputable section

def slab (a b : ℝ) : Set Total := configurations ∩ (fun z : Total ↦ (parameter z).1) ⁻¹' Icc a b

theorem measurable_slab (a b : ℝ) : MeasurableSet (slab a b) :=
  TetrahedronLocalization.measurableSet_configurations.inter
    (measurableSet_Icc.preimage contDiff_parameter.continuous.fst.measurable)

theorem edge_distinct {z : Total} (hz : z ∈ configurations) (i : Fin 6) :
    (edgeProjection i z).2.1 ≠ (edgeProjection i z).2.2 := by
  apply hz.2.ne
  fin_cases i <;> decide

theorem vertices_pack (q : Base) (v : Points) : vertex (packConfiguration q v) = v :=
  funext (vertex_packConfiguration q v)

theorem opposite_formula (T : CutTorus) (z : Total) : opposite T z =
    packConfiguration ((1-(parameter z).1),(parameter z).2) (fun i ↦ T.clutch (parameter z).2 (vertex z i)) := by
  simp [opposite,radial_formula,fiber_formula,CutPanelMaps.base,reflect,vertices_pack]

theorem opposite_injective (T : CutTorus) : Function.Injective (opposite T) := by
  have hi : Function.Injective (radial reflect) := by
    intro z w h
    have he := pack.injective h
    have hb := congrArg Prod.fst he
    have hs := congrArg Prod.fst hb
    change 1-(parameter z).1 = 1-(parameter w).1 at hs
    have ht := congrArg Prod.snd hb
    have hv := congrArg Prod.snd he
    exact pack.symm.injective (Prod.ext (Prod.ext (by linarith : (parameter z).1 = (parameter w).1) ht) hv)
  exact hi.comp (fiber_injective T)

theorem opposite_maps (T : CutTorus) {z : Total} (hz : z ∈ slab (2/3) 1) : opposite T z ∈ slab 0 (1/3) := by
  rw [opposite_formula]
  have hu := hz.1.1.2
  have hs : (parameter z).1 ∈ Icc (2/3) 1 := hz.2
  have hx := hz.1.2
  refine ⟨⟨?_,?_⟩,?_⟩
  · change (1-(parameter z).1,(parameter z).2) ∈ square
    exact ⟨⟨by linarith [hs.2],by linarith [hs.1]⟩,hu⟩
  · rw [vertices_pack]
    exact fun _ _ he ↦ hx ((T.clutch (parameter z).2).injective he)
  · change 0 ≤ 1-(parameter z).1 ∧ 1-(parameter z).1 ≤ 1/3
    constructor <;> linarith [hs.1,hs.2]

theorem opposite_image (T : CutTorus) : opposite T '' slab (2/3) 1 = slab 0 (1/3) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨v,hv,rfl⟩
    exact opposite_maps T hv
  intro w hw
  let z := packConfiguration (1-(parameter w).1,(parameter w).2) (fun i ↦ (T.clutch (parameter w).2).symm (vertex w i))
  have hs : (parameter w).1 ∈ Icc 0 (1/3) := hw.2
  have hv : Function.Injective (vertex z) := by
    rw [show vertex z = _ from vertices_pack _ _]
    exact fun _ _ he ↦ hw.1.2 ((T.clutch (parameter w).2).symm.injective he)
  refine ⟨z,⟨⟨?_,hv⟩,?_⟩,?_⟩
  · change (1-(parameter w).1,(parameter w).2) ∈ square
    exact ⟨⟨by linarith [hs.2],by linarith [hs.1]⟩,hw.1.1.2⟩
  · change 2/3 ≤ 1-(parameter w).1 ∧ 1-(parameter w).1 ≤ 1
    constructor <;> linarith [hs.1,hs.2]
  · rw [opposite_formula]
    simp only [z,parameter_packConfiguration,vertex_packConfiguration,Diffeomorph.apply_symm_apply,sub_sub_cancel]
    exact packConfiguration_eta w

variable {T : CutTorus}

theorem cap_pair_pullback (H : CutCap.Filling T) {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    interior (CutPanels.right H) z = pull (oppositePair T) (interior (CutPanels.left H)) z := by
  have hd' := (T.clutch z.1.2).injective.ne hd
  unfold CutPanels.right CutPanels.left
  rw [interior_fiber T _ hd,pull_eq_of_value (fiberPair T) (x := z)
    (interior_radial CutPanels.smooth_rightClock (RelativeCutCap.form H) (z := fiberPair T z) hd'),
    pull_eq_of_value (oppositePair T) (x := z)
    (interior_radial CutPanels.smooth_leftClock (RelativeCutCap.form H) (z := oppositePair T z) hd')]
  exact CylinderExchange.pull_commute _ rfl (smooth_fiberPair T).contDiffAt (smooth_pair CutPanels.smooth_rightClock).contDiffAt
    (smooth_oppositePair T).contDiffAt (smooth_pair CutPanels.smooth_leftClock).contDiffAt

theorem paired_on_slab (H : CutCap.Filling T) {z : Total} (hz : z ∈ slab (2/3) 1) (i : Fin 6) :
    interior (CutPanels.form H) (edgeProjection i z) =
    pull (oppositePair T) (interior (CutPanels.form H)) (edgeProjection i z) := by
  let w := edgeProjection i z
  have hd := edge_distinct hz.1 i
  have h := opposite_maps T hz
  have he : oppositePair T w = edgeProjection i (opposite T z) := congrFun (opposite_projection T i) z
  have hL := CutPanels.on_left H (z := edgeProjection i (opposite T z)) h.1.1.2 h.2.2 (edge_distinct h.1 i)
  have hl : interior (CutPanels.form H) (oppositePair T w) = interior (CutPanels.left H) (oppositePair T w) := by rw [he]; exact hL
  exact (CutPanels.on_right H (z := w) hz.1.1.2 hz.2.1 hd).trans
    ((cap_pair_pullback H hd).trans (pull_eq_of_value (oppositePair T) (x := w) hl).symm)

theorem opposite_integrals (H : CutCap.Filling T) :
    (∫ z in slab (2/3) 1, density (CutPanels.form H) z) +
    (∫ z in slab 0 (1/3), density (CutPanels.form H) z) = 0 := by
  rw [← opposite_image T]
  apply CapCancellation.opposite_integrals_of_pair_pullback (χ := oppositePair T) (measurable_slab _ _)
    (fun z _ ↦ (smooth_opposite T).differentiable (by simp) z) (opposite_injective T).injOn
    (fun z _ ↦ (opposite_det T z).le) (fun _ _ i ↦ (smooth_oppositePair T).differentiable (by simp) _)
    (opposite_projection T)
  exact fun _ hz i ↦ paired_on_slab H hz i

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelCancellation
