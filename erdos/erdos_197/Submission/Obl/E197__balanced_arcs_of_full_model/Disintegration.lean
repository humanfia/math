import Submission.Obl.E197__exists_flow_detecting_residue_arcs
import Submission.Lib.RetainedColourWeights

namespace Submission.Obl.E197__balanced_arcs_of_full_model

open Submission.Lib.RankedDilation Submission.Lib.ResidueArcs
open Submission.Lib.RankInheritance Submission.Obl.E197__exists_flow_detecting_residue_arcs
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

noncomputable section

private local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
private local instance (m : Model) : IsMarkovKernel (fibre m) := fibre_markov m
local notation "E" => expMeasure 1

abbrev Base := ℝ × Phase

def projectBase (m : Model) : Base → Base := Prod.map id (project m.ordinaryCoordinate)

theorem measurable_projectBase (m : Model) : Measurable (projectBase m) :=
  measurable_id.prodMap (measurable_project _)

/-- Couple the real coordinates identically and disintegrate only the phase. -/
def liftBase (m : Model) : Kernel Base Base := Kernel.id ∥ₖ fibre m

local instance (m : Model) : IsMarkovKernel (liftBase m) := by delta liftBase; infer_instance

theorem liftBase_apply (m : Model) (x : ℝ) (s : Phase) :
    liftBase m (x,s) = (fibre m s).map (Prod.mk x) := by
  rw [liftBase, Kernel.parallelComp_apply, Kernel.id_apply, Measure.dirac_prod]

theorem base_graph {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Full e) :
    ((E).prod m.ordinaryHaar) ⊗ₘ liftBase m =
      ((E).prod m.haar).map (fun p ↦ (projectBase m p, p)) := by
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  have hπ := measurable_project m.ordinaryCoordinate
  have hgraph : Measurable (fun b : Base ↦ (projectBase m b, b)) := (measurable_projectBase m).prodMk measurable_id
  apply Measure.ext_of_lintegral _ fun g hg ↦ ?_
  rw [Measure.lintegral_compProd hg, lintegral_map hg hgraph,
    lintegral_prod _ hg.lintegral_kernel_prod_right'.aemeasurable,
    lintegral_prod (fun a : Base ↦ g (projectBase m a, a)) (hg.comp hgraph).aemeasurable]
  apply lintegral_congr fun x ↦ ?_
  let f (sz : Phase × Phase) := g ((x, sz.1), (x, sz.2))
  have hf : Measurable f := hg.comp ((measurable_const.prodMk measurable_fst).prodMk
    (measurable_const.prodMk measurable_snd))
  have h := Measure.lintegral_compProd (μ := m.ordinaryHaar) (κ := fibre m) hf
  rw [ordinary_fibre_disintegration hm, lintegral_map hf (show Measurable (fun z ↦ (project m.ordinaryCoordinate z, z)) from hπ.prodMk measurable_id)] at h
  apply Eq.trans _ h.symm
  apply lintegral_congr fun s ↦ ?_
  rw [liftBase_apply]
  exact lintegral_map (show Measurable (fun b ↦ g ((x,s),b)) from hg.comp measurable_prodMk_left)
    measurable_prodMk_left

end
end Submission.Obl.E197__balanced_arcs_of_full_model
