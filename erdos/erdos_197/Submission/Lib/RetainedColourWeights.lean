-- Adapted from: here:o012
import Submission.Lib.RankInheritance
import Submission.Lib.NormalizedDilation.Projection

/-! The real and phase marginal of retained laws and the transport of their colour
weights under dilation, both on the retained phases and on projected phases. -/

namespace Submission.Lib.RetainedColourWeights

open Submission.Lib.RankedDilation Submission.Lib.RankInheritance
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

theorem project_base {P : Law} {haar : Measure Phase} [IsFiniteMeasure haar]
    (hb : Measure.map Prod.fst (P : Measure Entry) = (expMeasure 1).prod haar) (i : ℕ → ℕ) :
    Measure.map Prod.fst (projectLaw i P : Measure Entry) =
      (expMeasure 1).prod (Measure.map (project i) haar) := by
  let proj := Prod.map (id : ℝ → ℝ) (project i)
  have hp : Measurable proj := measurable_id.prodMap (measurable_project i)
  change Measure.map Prod.fst ((P : Measure Entry).map (projectEntry i)) = _
  rw [Measure.map_map measurable_fst (measurable_projectEntry i)]
  change Measure.map (proj ∘ Prod.fst) _ = _
  rw [← Measure.map_map hp measurable_fst, hb,
    ← Measure.map_prod_map _ _ measurable_id (measurable_project i), Measure.map_id]

/-- A retained state has the same joint real and phase marginal as its ancestor. -/
theorem retained_base {m : Model} {X : System} {e : Bool → ℕ → ℕ}
    (hm : m.Full e) (hX : X.Retained m e) (P : X.states) :
    Measure.map Prod.fst (P.1 : Measure Entry) = (expMeasure 1).prod m.haar := by
  obtain ⟨-, -, -, -, hmass, -, -, -, -, -, hbase, -⟩ := hm.1
  let : IsProbabilityMeasure m.haar := ⟨hmass⟩
  obtain ⟨-, -, hacc, -, d, i, hd, -, -, heq⟩ := hX.2.2 P
  obtain ⟨-, -, -, -, hdMass, -, -, -, -, -, hdBase, -⟩ := hd.1
  let : IsProbabilityMeasure d.haar := ⟨hdMass⟩
  have hphase : Measure.map (project i) d.haar = m.haar := by
    rw [← phase_marginal_of_base hdBase, ← phase_projectLaw, heq]
    exact phase_marginal_accumulates hbase hacc
  rw [← heq, project_base hdBase, hphase]

private theorem layer_base (P : Law) (c : Bool) :
    Measure.map Prod.fst (layerRanks P c) =
      Measure.map Prod.fst ((P : Measure Entry).restrict {u | u.2.1 = c}) :=
  Measure.map_map measurable_fst (measurable_fst.prodMk measurable_snd.snd)

/-- If both laws have the common real-phase marginal, reranking cancels from the colour
weight and its argument is simply scaled in the real coordinate. -/
theorem weight_dilate {P Q : Law} {haar : Measure Phase} [IsFiniteMeasure haar]
    {t : ℝ} (ht : 0 < t) (hP : Measure.map Prod.fst (P : Measure Entry) = (expMeasure 1).prod haar)
    (hQ : Measure.map Prod.fst (Q : Measure Entry) = (expMeasure 1).prod haar)
    (hD : (Q : Measure Entry) = dilate t P) (c : Bool) :
    ∀ᵐ z ∂(expMeasure 1).prod haar, weight Q haar c z = weight P haar c (t * z.1, z.2) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let base := (expMeasure 1).prod haar
  let C := {u : Entry | u.2.1 = c}
  have hmC : MeasurableSet C := measurable_snd.fst (measurableSet_singleton c)
  let mass (R : Law) := Measure.map Prod.fst ((R : Measure Entry).restrict C)
  let ρ := (mass P).rnDeriv base
  have hmρ : Measurable ρ := Measure.measurable_rnDeriv _ _
  let f (z : ℝ × Phase) := (z.1 / t, z.2)
  let g (z : ℝ × Phase) := (t * z.1, z.2)
  let D (z : ℝ × Phase) := dilationDensity t z.1
  have hmf : Measurable f := (measurable_fst.div_const t).prodMk measurable_snd
  have hmg : Measurable g := (measurable_fst.const_mul t).prodMk measurable_snd
  have hmD : Measurable D := (measurable_dilationDensity t).comp measurable_fst
  have hmap (μ : Measure Entry) : Measure.map (Prod.fst ∘ dilatedEntry t P)
      (μ.withDensity (D ∘ Prod.fst)) = Measure.map f ((Measure.map Prod.fst μ).withDensity D) := by
    rw [NormalizedDilation.withDensity_map_eq _ measurable_fst hmD, Measure.map_map hmf measurable_fst]
    rfl
  have hb : Measure.map f (base.withDensity D) = base := by
    conv_rhs => rw [show base = _ from hQ.symm, hD, ← map_dilatedEntry,
      Measure.map_map measurable_fst (measurable_dilatedEntry t P)]
    change _ = Measure.map (Prod.fst ∘ dilatedEntry t P) ((P : Measure Entry).withDensity (D ∘ Prod.fst))
    rw [hmap, hP]
  have hc : mass Q = Measure.map f ((mass P).withDensity D) := by
    change Measure.map Prod.fst ((Q : Measure Entry).restrict C) = _
    rw [hD, ← map_dilatedEntry, Measure.restrict_map (measurable_dilatedEntry t P) hmC,
      Measure.map_map measurable_fst (measurable_dilatedEntry t P)]
    change Measure.map _ (((P : Measure Entry).withDensity (D ∘ Prod.fst)).restrict C) = _
    rw [restrict_withDensity hmC]
    exact hmap _
  have hle : mass P ≤ base := (Measure.map_mono Measure.restrict_le_self measurable_fst).trans_eq hP
  have hρ : base.withDensity ρ = mass P := (mass P).withDensity_rnDeriv_eq base hle.absolutelyContinuous
  have hρ' : (ρ ∘ g) ∘ f = ρ := by
    funext z
    change ρ (t * (z.1 / t), z.2) = ρ z
    rw [mul_comm, div_mul_cancel₀ _ ht.ne']
  have hdens : mass Q = base.withDensity (ρ ∘ g) := by
    rw [hc, ← hρ, ← withDensity_mul base hmρ hmD, mul_comm ρ D, withDensity_mul base hmD hmρ]
    conv_lhs => rw [← hρ', ← NormalizedDilation.withDensity_map_eq _ hmf (hmρ.comp hmg), hb]
  have ha := base.rnDeriv_withDensity (hmρ.comp hmg)
  rw [← hdens] at ha
  filter_upwards [ha] with z hz
  simpa only [weight, layer_base, ρ, g, mass, base, C, comp_apply] using congrArg ENNReal.toReal hz

theorem weight_step {m : Model} {X : System} {e : Bool → ℕ → ℕ}
    (hm : m.Full e) (hX : X.Retained m e) (P : X.states) (c : Bool) :
    ∀ᵐ z ∂(expMeasure 1).prod m.haar,
      weight (X.step P).1 m.haar c z = weight P.1 m.haar c (2 * z.1, z.2) := by
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  exact weight_dilate two_pos (retained_base hm hX P) (retained_base hm hX (X.step P))
    (hX.2.2 P).1 c

theorem projected_weight_step {m : Model} {X : System} {e : Bool → ℕ → ℕ}
    (hm : m.Full e) (hX : X.Retained m e) (P : X.states) (i : ℕ → ℕ) (c : Bool) :
    let haar := Measure.map (project i) m.haar
    ∀ᵐ z ∂(expMeasure 1).prod haar, weight (projectLaw i (X.step P).1) haar c z =
      weight (projectLaw i P.1) haar c (2 * z.1, z.2) := by
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  apply weight_dilate two_pos (project_base (retained_base hm hX P) i)
    (project_base (retained_base hm hX (X.step P)) i)
  change Measure.map _ ((X.step P).1 : Measure Entry) = _
  rw [(hX.2.2 P).1]
  exact NormalizedDilation.map_dilate_eq i 2 P.1

end Submission.Lib.RetainedColourWeights
