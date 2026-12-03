import Submission.Obl.E197__exists_mixed_residues_of_invariant_means.Factors

namespace Submission.Obl.E197__exists_mixed_residues_of_invariant_means

open Filter MeasureTheory ProbabilityTheory Set Submission.Lib.RankedDilation
open scoped ENNReal Topology
noncomputable section

local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one

private local instance (P : Law) (c : Bool) : IsFiniteMeasure (layerRanks P c) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

private def colourSet (c : Bool) : Set Entry := {u | u.2.1 = c}

private theorem colourSet_measurable (c : Bool) : MeasurableSet (colourSet c) :=
  measurable_snd.fst (measurableSet_singleton _)

theorem fst_layerRanks (P : Law) (c : Bool) :
    (layerRanks P c).fst = ((P : Measure Entry).restrict (colourSet c)).map Prod.fst := by
  change Measure.map Prod.fst (Measure.map _ _) = _
  rw [Measure.map_map measurable_fst (measurable_fst.prodMk measurable_snd.snd)]
  rfl

theorem ae_weight_add {P : Law} {haar : Measure Phase} [IsFiniteMeasure haar]
    (hbase : Measure.map Prod.fst (P : Measure Entry) = (expMeasure 1).prod haar) :
    ∀ᵐ u ∂(expMeasure 1).prod haar, weight P haar false u + weight P haar true u = 1 := by
  let μ := (expMeasure 1).prod haar
  let ν := fun c ↦ (layerRanks P c).fst
  have hcompl : colourSet true = (colourSet false)ᶜ := by
    ext u
    simp [colourSet]
  have hsum : ν false + ν true = μ := by
    dsimp only [ν]
    rw [fst_layerRanks, fst_layerRanks, hcompl, ← Measure.map_add,
      Measure.restrict_add_restrict_compl (colourSet_measurable false)]
    · exact hbase
    · exact measurable_fst
  have h := Measure.rnDeriv_add (ν false) (ν true) μ
  rw [hsum] at h
  filter_upwards [h, Measure.rnDeriv_self μ, Measure.rnDeriv_ne_top (ν false) μ,
    Measure.rnDeriv_ne_top (ν true) μ] with u hu h1 hf ht
  change ((ν false).rnDeriv μ u).toReal + ((ν true).rnDeriv μ u).toReal = 1
  rw [← ENNReal.toReal_add hf ht]
  change μ.rnDeriv μ u = (ν false).rnDeriv μ u + (ν true).rnDeriv μ u at hu
  rw [← hu, h1, ENNReal.toReal_one]

/-- Jointly measurable kernel of ordinary-coordinate entries as the retained state varies. -/
def ordinaryLaws (X : System) (m : Model) : Kernel X.states Entry where
  toFun P := (projectLaw m.ordinaryCoordinate P.1 : Measure Entry)
  measurable' := (Measure.measurable_map _ (measurable_projectEntry _)).comp
    (measurable_subtype_coe.comp measurable_subtype_coe)

local instance (X : System) (m : Model) : IsMarkovKernel (ordinaryLaws X m) :=
  ⟨fun P ↦ inferInstanceAs (IsProbabilityMeasure (projectLaw m.ordinaryCoordinate P.1 : Measure Entry))⟩

private def colourMarginals (X : System) (m : Model) (c : Bool) : Kernel X.states (ℝ × Phase) :=
  ((ordinaryLaws X m).restrict (colourSet_measurable c)).map Prod.fst

private local instance (X : System) (m : Model) (c : Bool) : IsFiniteKernel (colourMarginals X m c) := by
  delta colourMarginals
  infer_instance

private theorem colourMarginals_apply (X : System) (m : Model) (c : Bool) (P : X.states) :
    colourMarginals X m c P = (layerRanks (projectLaw m.ordinaryCoordinate P.1) c).fst := by
  rw [colourMarginals, Kernel.map_apply _ measurable_fst, Kernel.restrict_apply, fst_layerRanks]
  rfl

/-- Weight of the first colour, truncated on exceptional sections so that it lies
in the unit interval at every state, real coordinate and residue. -/
def jointWeightFalse (X : System) (m : Model) (v : X.states × ℝ × Phase) : ℝ :=
  min 1 ((colourMarginals X m false).rnDeriv
    (Kernel.const X.states ((expMeasure 1).prod m.ordinaryHaar)) v.1 v.2).toReal

def jointWeight (X : System) (m : Model) (c : Bool) (v : X.states × ℝ × Phase) : ℝ :=
  if c then 1 - jointWeightFalse X m v else jointWeightFalse X m v

theorem measurable_jointWeight (X : System) (m : Model) (c : Bool) :
    Measurable (jointWeight X m c) := by
  have h : Measurable (jointWeightFalse X m) :=
    measurable_const.min (Kernel.measurable_rnDeriv _ _).ennreal_toReal
  cases c
  · exact h
  · exact measurable_const.sub h

theorem jointWeight_mem_unit (X : System) (m : Model) (c : Bool) (v : X.states × ℝ × Phase) :
    jointWeight X m c v ∈ Icc 0 1 := by
  have h0 : 0 ≤ jointWeightFalse X m v := le_min zero_le_one ENNReal.toReal_nonneg
  have h1 : jointWeightFalse X m v ≤ 1 := min_le_left _ _
  cases c <;> simp only [jointWeight, Bool.false_eq_true, ↓reduceIte, mem_Icc]
  · exact ⟨h0,h1⟩
  · constructor <;> linarith

theorem jointWeight_add (X : System) (m : Model) (v : X.states × ℝ × Phase) :
    jointWeight X m false v + jointWeight X m true v = 1 := by
  simp [jointWeight]

theorem jointWeight_eq (X : System) (m : Model) [IsFiniteMeasure m.ordinaryHaar]
    (P : X.states) (c : Bool)
    (hbase : Measure.map Prod.fst (projectLaw m.ordinaryCoordinate P.1 : Measure Entry) =
      (expMeasure 1).prod m.ordinaryHaar) :
    ∀ᵐ u ∂(expMeasure 1).prod m.ordinaryHaar,
      jointWeight X m c (P,u) = weight (projectLaw m.ordinaryCoordinate P.1) m.ordinaryHaar c u := by
  let ρ := (expMeasure 1).prod m.ordinaryHaar
  have he := Kernel.rnDeriv_eq_rnDeriv_measure (κ := colourMarginals X m false)
    (η := Kernel.const X.states ρ) (a := P)
  rw [Kernel.const_apply, colourMarginals_apply] at he
  filter_upwards [he, ae_weight_add hbase] with u hu hadd
  let Q := projectLaw m.ordinaryCoordinate P.1
  have htrue : 0 ≤ weight Q m.ordinaryHaar true u := ENNReal.toReal_nonneg
  have hle : weight Q m.ordinaryHaar false u ≤ 1 := by linarith
  have hf : jointWeightFalse X m (P,u) = weight Q m.ordinaryHaar false u := by
    change min 1 _ = _
    rw [hu]
    exact min_eq_right hle
  cases c
  · exact hf
  · change 1 - jointWeightFalse X m (P,u) = _
    rw [hf]
    linarith

/-- Average the jointly measurable weights in the state and layer variables.
Taking the layer measure to be normalized logarithmic measure gives the invariant mean. -/
def averagedWeight (X : System) (m : Model) (ν : Measure ℝ) (c : Bool) (s : Phase) : ℝ :=
  ∫ z : X.states × ℝ, jointWeight X m c (z.1,z.2,s) ∂(X.invariant : Measure X.states).prod ν

theorem measurable_averagedWeight (X : System) (m : Model) (ν : Measure ℝ) [SFinite ν] (c : Bool) :
    Measurable (averagedWeight X m ν c) := by
  have h : Measurable (fun p : (X.states × ℝ) × Phase ↦ jointWeight X m c (p.1.1,p.1.2,p.2)) :=
    (measurable_jointWeight X m c).comp (by fun_prop)
  exact h.stronglyMeasurable.integral_prod_left'.measurable

theorem averagedWeight_add (X : System) (m : Model) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (s : Phase) : averagedWeight X m ν false s + averagedWeight X m ν true s = 1 := by
  let samples := (X.invariant : Measure X.states).prod ν
  have hi (c : Bool) : Integrable (fun z : X.states × ℝ ↦ jointWeight X m c (z.1,z.2,s)) samples := by
    apply memLp_one_iff_integrable.mp
    apply MemLp.of_bound ((measurable_jointWeight X m c).comp (by fun_prop)).aestronglyMeasurable 1
    filter_upwards with z
    exact (abs_le.mpr ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (jointWeight_mem_unit _ _ _ _).1,
      (jointWeight_mem_unit _ _ _ _).2⟩)
  delta averagedWeight
  rw [← integral_add (hi false) (hi true)]
  simp [jointWeight_add, samples]

end
end Submission.Obl.E197__exists_mixed_residues_of_invariant_means
