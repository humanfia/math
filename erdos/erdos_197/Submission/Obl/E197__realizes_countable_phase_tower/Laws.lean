import Submission.Obl.E197__realizes_countable_phase_tower.Coordinates
import Submission.Lib.RankLawCompactness
import Submission.Lib.RankInheritance.Domains

namespace Submission.Obl.E197__realizes_countable_phase_tower

open Submission.Lib.RankedDilation Submission.Lib.NormalizedDilation
open Filter Set Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal Topology

noncomputable section
namespace Tower

variable {e : Bool → ℕ → ℕ} (T : Tower e)

def padLaw (n : ℕ) : Law := projectLaw (T.pad n) (T.stage n).law

def padHaar (n : ℕ) : ProbabilityMeasure Phase :=
  ProbabilityMeasure.map (⟨(T.stage n).haar, ⟨(T.realizes n).2.2.2.2.1⟩⟩ : ProbabilityMeasure Phase)
    (project (T.pad n))

theorem pad_normalized (n : ℕ) : T.padLaw n ∈ normalized (T.padHaar n) := by
  obtain ⟨-, -, -, -, hp, -, -, -, -, -, hb, hr, -⟩ := T.realizes n
  exact Submission.Lib.RankLawCompactness.project_mem_normalized
    (h := ⟨(T.stage n).haar, ⟨hp⟩⟩) ⟨hb, hr⟩ (T.pad n)

variable {P : Law} {s : ℕ → ℕ}

def phaseMarginal (P : Law) : ProbabilityMeasure Phase := P.map fun u ↦ u.1.2

theorem tendsto_padHaar (hP : Tendsto (T.padLaw ∘ s) atTop (𝓝 P)) :
    Tendsto (T.padHaar ∘ s) atTop (𝓝 (phaseMarginal P)) := by
  have hf : Continuous phaseMarginal := ProbabilityMeasure.continuous_map (continuous_snd.comp continuous_fst)
  apply ((hf.tendsto P).comp hP).congr'
  apply Eventually.of_forall
  intro j
  apply ProbabilityMeasure.toMeasure_injective
  exact Submission.Lib.RankInheritance.phase_marginal_of_base (haar := (T.padHaar (s j) : Measure Phase))
    (T.pad_normalized (s j)).1

theorem limit_supported (hs : Tendsto s atTop atTop) (hP : Tendsto (T.padLaw ∘ s) atTop (𝓝 P)) :
    ∀ᵐ x ∂(phaseMarginal P : Measure Phase), x ∈ T.group := by
  simp only [group, AddSubgroup.mem_iInf, ae_all_iff]
  intro n
  let C : Set Phase := T.groupAt n
  have hzero : (fun j ↦ (T.padHaar (s j) : Measure Phase) Cᶜ) =ᶠ[atTop] fun _ ↦ 0 := by
    filter_upwards [hs.eventually_ge_atTop n] with j hj
    change ((T.stage (s j)).haar.map (project (T.pad (s j)))) Cᶜ = 0
    rw [Measure.map_apply (continuous_coords _).measurable (T.closed_groupAt n).measurableSet.compl]
    apply ae_iff.mp
    filter_upwards [(T.realizes (s j)).2.2.2.2.2.1] with x hx
    exact T.pad_mem_groupAt hj hx
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (T.tendsto_padHaar hP)
    (T.closed_groupAt n).isOpen_compl
  change (phaseMarginal P : Measure Phase) Cᶜ ≤ atTop.liminf (fun j ↦ (T.padHaar (s j) : Measure Phase) Cᶜ) at h
  rw [liminf_congr hzero, liminf_const] at h
  exact ae_iff.mpr (nonpos_iff_eq_zero.mp h)

private def translate (z : Phase) (μ : ProbabilityMeasure Phase) : ProbabilityMeasure Phase :=
  ((diracProba z).prod μ).map fun x ↦ x.1 + x.2

private theorem coe_translate (z : Phase) (μ : ProbabilityMeasure Phase) :
    (translate z μ : Measure Phase) = (μ : Measure Phase).map (fun x ↦ z + x) := by
  change Measure.map _ ((Measure.dirac z).prod (μ : Measure Phase)) = _
  rw [Measure.dirac_prod, Measure.map_map measurable_add measurable_prodMk_left]
  rfl

theorem limit_invariant (hs : Tendsto s atTop atTop) (hP : Tendsto (T.padLaw ∘ s) atTop (𝓝 P))
    {x : Phase} (hx : x ∈ T.group) :
    Measure.map (fun y ↦ x+y) (phaseMarginal P) = (phaseMarginal P : Measure Phase) := by
  let z n := project (block n) x
  let x' n := project (T.pad n) (z n)
  have htrans (n : ℕ) : translate (x' n) (T.padHaar n) = T.padHaar n := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [coe_translate]
    change Measure.map (fun y ↦ x' n + y) (Measure.map (project (T.pad n)) (T.stage n).haar) = _
    have hmeas := (continuous_coords (T.pad n)).measurable
    rw [Measure.map_map (g := fun y ↦ x' n + y) (measurable_id.const_add _) hmeas]
    change Measure.map (project (T.pad n) ∘ fun y ↦ z n + y) _ = _
    rw [← Measure.map_map (f := fun y ↦ z n + y) hmeas (measurable_id.const_add _)]
    obtain ⟨-, -, -, -, -, -, hinv, -⟩ := T.realizes n
    rw [hinv _ ((T.project_group n).subset (mem_image_of_mem _ hx))]
    rfl
  have hH := T.tendsto_padHaar hP
  have hdir := (continuous_diracProba.tendsto x).comp ((T.tendsto_pad_of_mem hx).comp hs)
  let : TopologicalSpace (ProbabilityMeasure Phase × ProbabilityMeasure Phase) := instTopologicalSpaceProd
  have hprod : Tendsto (fun j ↦ (diracProba (x' (s j))).prod (T.padHaar (s j))) atTop
      (𝓝 ((diracProba x).prod (phaseMarginal P))) :=
    (ProbabilityMeasure.continuous_prod.tendsto (diracProba x, phaseMarginal P)).comp
      (hdir.prodMk_nhds hH)
  have ht : Tendsto (fun j ↦ translate (x' (s j)) (T.padHaar (s j))) atTop
      (𝓝 (translate x (phaseMarginal P))) :=
    (ProbabilityMeasure.continuous_map continuous_add).continuousAt.tendsto.comp hprod
  rw [← coe_translate]
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique
    (ht.congr' (.of_forall fun j ↦ htrans (s j))) hH)

end Tower
end
end Submission.Obl.E197__realizes_countable_phase_tower
